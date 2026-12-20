"""Rebuild all proof sources from the pinned repositories and this working tree."""
from __future__ import annotations

import argparse
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

from scopes import PREFIX, SCOPES, resolve

HERE = Path(__file__).resolve().parents[1]
REPO = HERE.parent
LOCK = HERE / "evidence" / "upstream.sha256"
LONG = """LongEdges LongGraph LongGirth LongCycles LongCut LongFlow LongRescale LongWalk LongTrips
LongClock LongCode LongServe LongGrowth LongRate LongLift LongTheorem""".split()
IMPORT = re.compile(r"^(?:(?:public|private|meta) )*import (?:all )?([\w.]+)", re.M)


def require(check, message):
    if not check:
        raise ValueError(message)


def write(p, text):
    p.parent.mkdir(exist_ok=True, parents=True)
    if not p.exists() or p.read_text() != text:
        p.write_text(text)


def upstream(work, roots):
    """Verify each source, preserve dependency order and put each body in a section."""
    table, indices, ancestry = {}, {}, {}
    imports = defaultdict(dict)
    parts = defaultdict(list)
    filenames = set()
    openings = 0
    private_open = re.compile(r"^(open private\s+[\w.\s']+?\s+from\s+)(OAI\.[\w.]+)", re.M)
    for i, line in enumerate(LOCK.read_text().splitlines()):
        digest, unit, path = line.split()
        rel = Path(path).relative_to("src")
        require(".." not in rel.parts and rel.suffix == ".lean", path)
        require(re.fullmatch(r"Proof[0-9]+|Lemmata[.\w]+", unit), unit)
        file = roots[rel.parts[0]] / rel
        data = file.read_bytes()
        require(sha256(data).hexdigest() == digest, f"Source mismatch at {file}")
        text = data.decode()
        old = ".".join(rel.with_suffix("").parts)
        require(old not in table, f"Repeated module: {old}")
        table[old] = unit
        indices[old] = i
        ancestry[old] = 1 << i
        deps = IMPORT.findall(text)
        for dep in deps:
            if dep not in table:
                require(dep.split(".")[0] in ("Lean", "Std", "Mathlib"),
                        f"Unknown or forward dependency: {dep} in {old}")
            ancestry[old] |= ancestry.get(dep, 0)
            mod = table.get(dep, dep)
            if mod != unit:
                imports[unit][mod] = None
        if unit.startswith("Lemmata."):
            require(unit == old, unit)
            parts[unit].append(text)
        else:
            body, count = re.subn(r"^import (?:all )?[\w.]+.*$", "", text, flags=re.M)
            require(count == len(deps), f"Unexpected import syntax in {old}")
            # Batteries' open-private command stores the source module name.
            # Rewrite that module reference only. Inside one unit private
            # declarations are already in scope and need no re-opening.
            def redirect(match):
                target = table[match[2]]
                return "" if unit == target else match[1] + target
            body, moved = private_open.subn(redirect, body)
            require(moved == text.count("open private"), f"Unrecognized private import in {old}")
            openings += moved
            body = resolve(old, body, ancestry[old], indices)
            parts[unit].append(f"\n-- {old}\nsection Source{i}\n{body}\nend Source{i}\n")
    require(all(PREFIX + k in table for k in SCOPES), "Review scope adjustments")
    require(openings == 750, "Review private module references")
    require(len(table) == 7496, "Incomplete upstream inventory")
    seen = set()
    plan = {}
    for unit, bodies in parts.items():
        deps = list(imports[unit])
        require(all(d in seen or d not in parts for d in deps), f"Build order at {unit}")
        seen.add(unit)
        header = "" if unit.startswith("Lemmata.") else "".join(f"import {d}\n" for d in deps)
        path = work / "pack" / (unit.replace(".", "/") + ".lean")
        require(path not in filenames, str(path))
        filenames.add(path)
        write(path, header + "".join(bodies))
        plan[unit] = deps
    return table, plan


def port(name, body):
    """Proof-local Mathlib renamings for the two earlier Lean 4.33.1 source trees."""
    names = {"if_pos": "ite_eq_left", "if_neg": "ite_eq_right",
             "if_true": "ite_true", "if_false": "ite_false",
             "dif_pos": "dite_eq_left", "dif_neg": "dite_eq_right",
             "prod_le_one": "prod_le_one₀"}
    expected = {"CausalProof": 11, "TensorProof": 1, "OrdersAndTraffic": 3,
                "FourierConstruction": 9}
    body, n = re.subn(r"\b(?:" + "|".join(names) + r")\b", lambda m: names[m[0]], body)
    require(n == expected.get(name, 0), f"Review the library calls in {name}: {n}")
    return body


def project(work, table):
    """Compile both the previous proof and the leaf theorem on a single toolchain."""
    raw = work / "raw"
    subprocess.run([sys.executable, str(REPO / "extensions" / "scripts" / "bundles.py"),
                    str(raw), "--native"], check=True, stdout=subprocess.DEVNULL)
    long_dir = HERE / "lean"
    require(sorted(LONG) == sorted(p.stem for p in long_dir.glob("*.lean")),
            "Check the leaf module inventory")
    seen = set()
    plan = {}

    def batch(unit, names, previous):
        parts, imports = [], list(previous)
        for name in names:
            path = (long_dir if name in LONG else raw) / (name + ".lean")
            body = path.read_text()
            if name not in LONG:
                body = port(name, body)
            for dep in IMPORT.findall(body):
                if dep.startswith("OAI."):
                    imports.append(table[dep])
                else:
                    require(dep == "Mathlib" or dep.startswith("Mathlib.") or dep in seen,
                            f"Unexpected project dependency: {dep} in {name}")
            body = re.sub(r"^import [^\n]+\n", "", body, flags=re.M)
            auto = "true" if name == "FourierConstruction" else "false"
            parts.append(f"\nsection Unit{name}\nset_option autoImplicit {auto}\n")
            parts.append(body)
            if name in LONG and "noncomputable section" in body:
                parts.append("\nend\n")
            parts.append(f"\nend Unit{name}\n")
            seen.add(name)
        plan[unit] = list(dict.fromkeys(imports))
        header = "".join("import " + dep + "\n" for dep in plan[unit])
        write(work / "paper" / (unit + ".lean"), header + "".join(parts))

    batch("Lower", ["CausalProof", "TensorProof", "PlaneConsequences"], ["Mathlib"])
    batch("Upper", ["FourierConstruction", "OrdersAndTraffic", "JointResult"], ["Lower"])
    batch("Tall", LONG, ["Upper"])
    batch("Final", ["NativeUse"], ["Tall"])
    return plan


def assemble(work, oai, fixed, lemmata):
    table, plan = upstream(work, {"OAI": oai, "FixedPointTheorems": fixed, "Lemmata": lemmata})
    local = project(work, table)
    write(work / "plan.json", json.dumps(plan, indent=1))
    write(work / "units.json", json.dumps(table, indent=1))
    write(work / "local.json", json.dumps(local, indent=1))
    print(f"Verified {len(table)} source files. Prepared {len(plan)} dependency units and {len(local)} local units.")
    return plan, local


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["work", "oai_lean", "patched_fixed", "patched_lemmata_lean"]:
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    assemble(args.work, args.oai_lean, args.patched_fixed, args.patched_lemmata_lean)
