#!/usr/bin/env python3
"""Regenerate the permutation and grid search trees in a temporary directory.

Use CPython 3 and a C++17 compiler with GNU extensions. This optional
check compares generated Lean source files byte for byte. The mathematical
verification is performed separately in Lean.
"""
from pathlib import Path
import os
import shutil
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[1]
support = [
    "words.csv", "seeds.csv", "tables.py", "symtables.py",
    "pure/orbit.py", "pure/base.cpp", "pure/wed.cpp", "pure/gen.cpp",
    "pure/chunk.py", "pure/final.py", "pure/gbase.hpp", "pure/stages.cpp",
    "pure/gridgen.cpp", "pure/gridbatch.py",
]
def run(work, command, output=None):
    print(" ".join(command), flush=True)
    if output:
        with (work / output).open("wb") as sink:
            subprocess.run(command, check=True, cwd=work, stdout=sink)
    else:
        subprocess.run(command, check=True, cwd=work)

def regenerate(work):
    p = work / "pure"
    p.mkdir()
    for path in support:
        shutil.copyfile(root / path, work / path)
    compiler = os.environ.get("CXX", "g++")
    run(work, [sys.executable, "-m", "pure.orbit"])
    for name in ("gen", "stages", "gridgen"):
        run(p, [compiler, "-std=gnu++17", "-O3", name + ".cpp", "-o", name])
    run(p, ["./gen"], "plans.txt")
    run(work, [sys.executable, "-m", "pure.chunk"], "chunk.log")
    run(work, [sys.executable, "-m", "pure.final"])
    run(p, ["./stages"])
    run(p, ["./gridgen", "1", "0"], "grid10")
    run(work, [sys.executable, "-m", "pure.gridbatch"], "batch.log")
    files = sorted(work.glob("*.lean"))
    if not files:
        raise RuntimeError("no generated source files")
    wrong = [f.name for f in files if not (root / f.name).exists()
             or (root / f.name).read_bytes() != f.read_bytes()]
    if wrong:
        raise RuntimeError("different or missing generated sources: " + ", ".join(wrong))
    print("Matched", len(files), "generated Lean source files.")

if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        regenerate(Path(folder))
