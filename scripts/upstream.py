"""Rebuild the four dependency files from pinned upstream sources, with no opaque binaries."""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from time import sleep
from urllib.request import urlopen
import re
import subprocess

ROOT = Path(__file__).resolve().parent
PIN = "d8a83e95f2784780115951f4e26343f0de305676"
URL = f"https://raw.githubusercontent.com/openai/math/{PIN}/lean/"


def download(filename):
    for attempt in range(4):
        try:
            with urlopen(URL + filename, timeout=60) as reply:
                return reply.read()
        except OSError:
            if attempt == 3:
                raise
            sleep(2**attempt)


def prepare(out, source):
    entries = [row.split() for row in (ROOT/'upstream.sha256').read_text().splitlines()]
    if len(entries) != 162:
        raise ValueError("incomplete source list")

    def copy(row):
        expected, filename = row
        if not re.fullmatch(r"OAI/(?:[A-Za-z0-9_]+/)*[A-Za-z0-9_]+\.lean", filename):
            raise ValueError(filename)
        data = (source/filename).read_bytes() if source else download(filename)
        if sha256(data).hexdigest() != expected:
            raise ValueError(f"Wrong source hash for {filename}")
        path = out/filename
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)

    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(copy, entries))
    print(f"Verified {len(entries)} Lean files from openai/math at {PIN}.")
    subprocess.run(["patch","-s","-f","-p0","-i",str(ROOT/'compatibility.patch')],
                   check=True, cwd=out)
    seen = set()
    for group, start in enumerate(range(0, len(entries), 42)):
        parts = [("import Mathlib\nimport Lean.Elab.Tactic.Omega\n" if group == 0
                  else f"import PrimeGroup{group-1}\n")]
        for k, (_, filename) in enumerate(entries[start:start+42], start):
            name = filename[:-5].replace('/', '.')
            text = (out/filename).read_text()
            for dep in re.findall(r'^(?:public )?import ([\w.]+)', text, re.M):
                if dep not in seen and not dep.startswith(('Mathlib.', 'Lean.')) and dep != 'Mathlib':
                    raise ValueError(f"Missing dependency {dep} of {name}")
            seen.add(name)
            text = re.sub(r'^(?:public )?import [\w.]+.*$', '', text, flags=re.M)
            parts += [f'\n-- {name}\nsection Source{k}\n', text, f'\nend Source{k}\n']
        payload = ''.join(parts).encode()
        target = out/f'PrimeGroup{group}.lean'
        target.write_bytes(payload)
        print(sha256(payload).hexdigest(), target.name)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("out", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--source", type=Path, help="the lean directory of an openai/math checkout")
    mode.add_argument("--fetch", action="store_true", help="fetch the pinned source files from GitHub")
    args = parser.parse_args()
    prepare(args.out.resolve(), args.source)
