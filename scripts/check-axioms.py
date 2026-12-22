#!/usr/bin/env python3
"""Run the axiom reports and require the complete list with only approved axioms."""
import json
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
config = json.loads((root / "comparator.json").read_text())
allowed = {"propext", "Classical.choice", "Quot.sound"}
if set(config["permitted_axioms"]) != allowed:
    sys.exit("Unexpected permitted axioms.")
expected = re.findall(r"^#print axioms (\S+)", (root / "Audit.lean").read_text(), re.M)
if expected[:6] != config["theorem_names"] or len(set(expected)) != 72 or len(expected) != 72:
    sys.exit("Unexpected audit list.")


def check(output):
    reports = re.findall(r"'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]", output)
    reports += [(name, "") for name in re.findall(r"'([^'\n]+)' does not depend on any axioms", output)]
    if sorted(x for x, _ in reports) != sorted(expected):
        sys.exit("Missing, repeated or unexpected axiom report.")
    for theorem, listing in reports:
        bad = {name.strip() for name in listing.split(",") if name.strip()} - allowed
        if bad:
            sys.exit(f"{theorem} uses unexpected axioms {sorted(bad)}")
    print(f"Verified the axiom lists of all {len(reports)} declarations.")


if __name__ == "__main__":
    result = subprocess.run(["lake", "env", "lean", "-j1", "Audit.lean"], cwd=root,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(result.stdout, end="")
    result.check_returncode()
    check(result.stdout)
