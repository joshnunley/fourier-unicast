"""Prepare a clean, pinned proof build in a new directory. Never edits an existing checkout."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import subprocess

from assemble import LOCK, require

OAI = "d8a83e95f2784780115951f4e26343f0de305676"
ML = "d13f23b723b8a846827a245b89c10fc7d3f11612"
FIXED = "770940ddf9878cf61952ed53d910b92bca841838"
LEMMATA = "a2dd430f283febd755a6ee6932d0b0fdabfb330c"
MANIFEST = "b0848e3682e0e50761a717d4ea92a40321db8d695a22d3790b3e8b8b13814168"
ML_MANIFEST = "8f67b2cf24143ac091cdb425e886c2164b2fc2d6fbccd6db9454b697f9541a67"
TOOLCHAIN = "leanprover/lean4:v4.34.1"


def git(path, *args):
    return subprocess.check_output(["git", *args], cwd=path, text=True).strip()


def checkout(path, url, ref, dirs=None):
    path.mkdir(parents=True, exist_ok=False)
    git(path, "init", "--quiet")
    git(path, "remote", "add", "origin", url)
    if dirs:
        git(path, "sparse-checkout", "init", "--cone")
        git(path, "sparse-checkout", "set", *dirs)
    git(path, "fetch", "--quiet", "--depth=1", *(["--filter=blob:none"] if dirs else []), "origin", ref)
    git(path, "-c", "advice.detachedHead=false", "checkout", "--quiet", "--detach", ref)
    require(git(path, "rev-parse", "HEAD") == ref, str(path))


def pins(directory, digest):
    raw = (directory / "lake-manifest.json").read_bytes()
    require(hashlib.sha256(raw).hexdigest() == digest, str(directory))
    require((directory / "lean-toolchain").read_text().strip() == TOOLCHAIN, str(directory))
    return {d["name"].strip("«»"): d for d in json.loads(raw)["packages"]}


def check_refs(work):
    root = work / "subset" / "lean"
    require(git(root, "rev-parse", "HEAD") == OAI, "Unexpected openai/math revision")
    ml = work / "ml"
    libs = pins(root, MANIFEST)
    for folder, library, ref in [("ml", "mathlib", ML), ("fixed", "fixed-point-theorems", FIXED),
                                  ("lemmata", "lemmata", LEMMATA)]:
        require(libs[library]["rev"] == ref and git(work / folder, "rev-parse", "HEAD") == ref,
                f"Unexpected revision of {library}")
    for name, dep in pins(ml, ML_MANIFEST).items():
        rev = dep["rev"]
        require(libs[name]["rev"] == rev, f"Unexpected mathlib dependency pin for {name}")
        require(git(ml / ".lake" / "packages" / name, "rev-parse", "HEAD") == rev, name)
    for label, folder in [("fixed-point-theorems", "fixed"), ("lemmata", "lemmata")]:
        patch = root / "patches" / f"{label}-lean4341.patch"
        git(work / folder, "apply", "--reverse", "--check", str(patch.resolve()))


def fetch(work):
    if work.exists():
        require(work.is_dir() and not any(work.iterdir()), "Supply a new or empty build directory")
    trees = {"lean/patches"}
    for line in LOCK.read_text().splitlines():
        _, _, path = line.split()
        if path.startswith("src/OAI/"):
            trees.add("lean/" + "/".join(Path(path).parts[1:4]))
    checkout(work / "subset", "https://github.com/openai/math.git", OAI, sorted(trees))
    root = work / "subset" / "lean"
    libs = pins(root, MANIFEST)
    for folder, name in [("fixed", "fixed-point-theorems"), ("lemmata", "lemmata"), ("ml", "mathlib")]:
        checkout(work / folder, libs[name]["url"], libs[name]["rev"])
        if name != "mathlib":
            git(work / folder, "apply", str((root / "patches" / f"{name}-lean4341.patch").resolve()))
    ml = work / "ml"
    for name, dep in pins(ml, ML_MANIFEST).items():
        checkout(ml / ".lake" / "packages" / name, dep["url"], dep["rev"])
    check_refs(work)
    subprocess.run(["lake", "exe", "cache", "get"], cwd=ml, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()
    (check_refs if args.check_only else fetch)(args.directory.resolve())
