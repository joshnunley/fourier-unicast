"""Build and audit all unicast theorems. Use a dedicated directory outside the repository."""
from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

from assemble import HERE, REPO, LOCK, assemble, require, write
from checkout import check_refs, fetch, TOOLCHAIN, ML_MANIFEST, ML

LEAN_COMMIT = "5045d0056413266e57c625dcd7c365b10e377c52"
KEYS = ["OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane", "ShiftNet.Orders.delivery_theorem",
        "ShiftNet.Long.high_girth", "ShiftNet.full_result", "ShiftNet.permutation_quotas"]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def hash_file(path):
    return digest(path.read_bytes())


def environment(work):
    ml = work / "ml"
    def lake(*args):
        return subprocess.check_output(["lake", "env", *args], cwd=ml, text=True).strip()

    lean = lake("which", "lean")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    require(LEAN_COMMIT in version and "version 4.34.1," in version, version)
    require((HERE / "lean-toolchain").read_text().strip() == TOOLCHAIN, "Incorrect toolchain")
    return lean, lake("printenv", "LEAN_PATH"), version


def audit(src, log, project):
    data = log.read_text()
    require(not re.search(r"\bsorry(Ax)?\b|\berror[:(]", data), f"Proof diagnostic in {log}")
    if project:
        subprocess.run([sys.executable, str(REPO / "extensions/scripts/bundles.py"),
                        "--audit", str(src), str(log)], check=True)
    return data


def closure(all_units, root):
    todo, seen = [root], set()
    while todo:
        name = todo.pop()
        if name in seen or name not in all_units:
            continue
        todo.extend(all_units[name])
        seen.add(name)
    require(seen == set(all_units), f"Detached units: {set(all_units) - seen}")


def objects(name, main):
    # Files using Lean's module system also export their private environment,
    # editor data and interpreter code. Imported modules can need all three.
    paths = [main]
    if name.startswith("Lemmata."):
        paths.extend(main.with_suffix(s) for s in (".olean.server", ".olean.private", ".ir", ".ir.sig"))
    return paths


def schedule(units, jobs, build):
    """Run only ready modules. Pass dependency keys in the original import order."""
    require(jobs > 0, "Choose a positive number of workers")
    todo = {name: (i, [d for d in deps if d in units])
            for i, (name, deps) in enumerate(units.items(), 1)}
    results, active = {}, {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while todo or active:
            for name in list(todo):
                if len(active) == jobs:
                    break
                i, deps = todo[name]
                if all(d in results for d in deps):
                    keys = [results[d][0] for d in deps]
                    active[pool.submit(build, i, name, keys)] = name
                    del todo[name]
            require(active, "Dependency cycle in build plan")
            finished, _ = wait(active, return_when=FIRST_COMPLETED)
            for task in finished:
                name = active.pop(task)
                results[name] = task.result()
    return results


def run(work, *, resume=False, audit_only=False, jobs=1):
    check_refs(work)
    upstream, local = assemble(work, work / "subset/lean", work / "fixed", work / "lemmata/lean")
    units = {**upstream, **local}
    closure(units, "Final")
    lean, libs, version = environment(work)
    print(version, flush=True)

    def build(i, name, keys):
        project = name in local
        area = "paper" if project else "pack"
        filename = area + "/" + name.replace(".", "/")
        src, obj, log, receipt = [work / (filename + suffix)
                                  for suffix in (".lean", ".olean", ".log", ".receipt")]
        outputs = objects(name, obj)
        inputs = [hash_file(src), version, ML, ML_MANIFEST]
        inputs.extend(keys)
        key = digest("\n".join(inputs).encode())
        source = inputs[0] + "  " + filename + ".lean\n"

        def stamp():
            return "\n".join([key, *(hash_file(path) for path in outputs), hash_file(log)]) + "\n"

        reuse = ((resume or audit_only) and all(p.is_file() for p in [receipt, log, *outputs])
                 and receipt.read_text() == stamp())
        if not reuse:
            require(not audit_only, f"No matching successful build of {name}")
            require(shutil.disk_usage(work).free > 4 * 1024**3, "Less than 4 GiB free")
            print(f"[{i}/{len(units)}] {name}", flush=True)
            receipt.unlink(missing_ok=True)
            for path in outputs:
                path.unlink(missing_ok=True)
            search = [str(work / "pack"), libs]
            if project:
                search.insert(0, str(work / "paper"))
            implicit = "true" if name.startswith("Lemmata.") else "false"
            command = [lean, "-j5" if project else "-j6", "-s65536", "-DautoImplicit=" + implicit,
                       "-R", area, "-o", filename + ".olean", filename + ".lean"]
            start = time.monotonic()
            with log.open("w") as stream:
                result = subprocess.run(command, cwd=work, stdout=stream, stderr=subprocess.STDOUT,
                                        env={**os.environ, "LEAN_PATH": os.pathsep.join(search)})
            require(result.returncode == 0 and all(p.is_file() for p in outputs), f"Lean failed. See {log}")
            print(f"  {name} finished in {time.monotonic() - start:.1f} s", flush=True)
        data = audit(src, log, project)
        if not reuse:
            write(receipt, stamp())
        return key, source, data

    results = schedule(units, jobs, build)
    sources = [results[name][1] for name in units]
    reports = [results[name][2] for name in local]
    diagnostics = [results[name][2] for name in upstream if results[name][2].strip()]
    save_evidence(work, version, sources, reports, diagnostics, upstream, local)


def save_evidence(work, version, sources, reports, diagnostics, upstream, local):
    all_logs = "".join(reports)
    names = re.findall(r"^'([^']+)' (?:depends on axioms|does not depend on any axioms)", all_logs, re.M)
    require(set(KEYS) <= set(names), "Missing one of the headline reports")
    out = work / "evidence"
    write(out / "generated.sha256", "".join(sources))
    write(out / "project.log", all_logs)
    write(out / "dependencies.log", "".join(diagnostics))
    summary = [version, f"Source manifest SHA-256 {hash_file(LOCK)}", f"Dependency units {len(upstream)}",
               f"Project units {len(local)}", f"Axiom reports {len(names)}", f"Distinct names {len(set(names))}",
               f"Dependency warnings {sum(s.count('warning:') for s in diagnostics)}",
               f"Project warnings {all_logs.count('warning:')}"]
    write(out / "summary.txt", "\n".join(summary) + "\n")
    print("\n".join(summary), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("work", type=Path, help="Isolated build directory")
    p.add_argument("--jobs", type=int, default=1, help="Concurrent Lean processes, each using up to six workers")
    g = p.add_mutually_exclusive_group()
    g.add_argument("--fetch", action="store_true", help="Fetch into a new directory, then build")
    g.add_argument("--resume", action="store_true", help="Reuse matching outputs of your own build")
    g.add_argument("--audit-only", action="store_true", help="Require matching receipts, skip compilation")
    args = p.parse_args()
    directory = args.work.resolve()
    require(REPO not in directory.parents and REPO != directory, "Use an external directory")
    require(args.jobs > 0, "Choose a positive number of workers")
    if args.fetch:
        fetch(directory)
    run(directory, resume=args.resume, audit_only=args.audit_only, jobs=args.jobs)
