#!/usr/bin/env python3
"""Compare the Section 13 table with Python and, optionally, a fresh Lean evaluation."""
import argparse
import csv
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LOCAL = re.compile(r"local (\d+) (\d+) leaves (\d+) floor (\d+)")
GLOBAL = "global cases 17697 minimum in millionths and n, j (1300, 20, 6)"


def manuscript_rows():
    with (ROOT / "verification/section13.tsv").open(encoding="utf-8", newline="") as f:
        rows = [
            (int(row["n_min"]), 0 if row["n_max"] == "inf" else int(row["n_max"]),
             int(row["accepted_intervals"]), int(row["floor_millionths"]))
            for row in csv.DictReader(f, delimiter="\t")
        ]
    if len(rows) != 24 or sum(row[2] for row in rows) != 2864:
        raise SystemExit("Unexpected number of groups or accepted intervals in the reference table.")
    return rows


def check(label, command, marker, expected):
    result = subprocess.run(command, cwd=ROOT, stdout=subprocess.PIPE, encoding="utf-8")
    if result.returncode:
        sys.stderr.write(result.stdout)
        raise SystemExit(result.returncode)
    lines = result.stdout.splitlines()
    if marker not in lines or lines.count(GLOBAL) != 1:
        raise SystemExit(f"{label} did not report the expected checks and global minimum.")
    actual = []
    for line in lines:
        if line.startswith("local "):
            match = LOCAL.fullmatch(line)
            if match is None:
                raise SystemExit(f"{label} produced an invalid row: {line}")
            actual.append(tuple(map(int, match.groups())))
    if len(actual) != len(expected):
        raise SystemExit(f"{label} reported {len(actual)} local groups, expected {len(expected)}.")
    for i, (row, ref) in enumerate(zip(actual, expected), start=1):
        if row != ref:
            raise SystemExit(f"{label} row {i}: got {row}, expected {ref}")
    print(f"PASS  {label} matches all 24 rows and 2,864 intervals.")
    print("      17,697 global pairs, minimum floor 1,300 millionths at (20, 6).")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="also build Packing.Checks and run Tables.lean")
    args = parser.parse_args()
    rows = manuscript_rows()
    check("Python", [sys.executable, "-I", "verify_packing.py"], "PASS", rows)
    if args.lean:
        subprocess.run(["lake", "build", "+Packing.Checks"], cwd=ROOT, check=True)
        check("Lean", ["lake", "env", "lean", "Tables.lean"],
              "flux true, geometry true, extra true, common true, large true", rows)


if __name__ == "__main__":
    main()
