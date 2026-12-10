"""Check that a Lean table of (label set, value) pairs is a given line of Rota's n=6/rays.txt.

Usage: python3 -I -B checks/row_matches_source.py <file.lean> <rays.txt> <line>
The source file is not redistributed here; CI downloads it from the pinned commit and checks
its SHA-256 before running this script.
"""
import re
import sys
from itertools import combinations

lean_path, rays_path, line = sys.argv[1], sys.argv[2], int(sys.argv[3])
pairs = re.findall(r"\(\{([A-F, ]+)\}, (\d+)\)", open(lean_path, encoding="utf-8").read())
table = [("".join(s.replace(",", " ").split()), int(v)) for s, v in pairs]
cols = ["".join(c) for k in range(1, 7) for c in combinations("ABCDEF", k)]
row = [int(x) for x in open(rays_path, encoding="ascii").read().splitlines()[line - 1].split()]
assert len(row) == 63, len(row)
assert [s for s, _ in table] == cols, "subset order differs from the source order"
assert [v for _, v in table] == row, "values differ from the source row"
print(f"PASS: the Lean table equals line {line} of rays.txt on all 63 subsets")
