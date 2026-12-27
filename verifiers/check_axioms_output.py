#!/usr/bin/env python3
# Copyright (c) 2026 Anders Houlberg. All rights reserved.
# Released under MIT license as described in the file LICENSE.
"""Strict Lean 4 `#print axioms` output validator.

Reads expected theorem list directly from `CheckAxioms.lean` and enforces:
  - Exact 1-to-1 coverage (every expected theorem appears exact once, zero extras, zero duplicates);
  - Every axiom reported for every theorem is contained in `{propext, Classical.choice, Quot.sound}`;
  - Zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms;
  - Zero unexpected/unparsed lines in the Lean output log.
Safe under `python3 -O -B` (zero bare asserts, zero floats).
"""

import re
import sys

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def parse_expected(check_lean_path):
    expected = []
    seen = set()
    with open(check_lean_path, encoding="utf-8") as f:
        for raw in f:
            line = raw.strip()
            m = re.match(r"^#print\s+axioms\s+([A-Za-z0-9_.'']+)$", line)
            if m:
                name = m.group(1)
                require(name not in seen, f"Duplicate #print axioms target in CheckAxioms.lean: {name}")
                seen.add(name)
                expected.append(name)
    require(len(expected) > 0, "No #print axioms directives found in CheckAxioms.lean")
    return expected


def check_axioms(check_lean_path, log_path):
    expected = parse_expected(check_lean_path)
    expected_set = set(expected)
    seen = {}
    with open(log_path, encoding="utf-8") as f:
        for lineno, raw in enumerate(f, start=1):
            line = raw.strip()
            if not line:
                continue
            m_none = re.match(r"^'([^']+)' does not depend on any axioms$", line)
            if m_none:
                name = m_none.group(1)
                require(name not in seen, f"Duplicate axiom output for {name} at line {lineno}")
                seen[name] = []
                continue
            m_dep = re.match(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]$", line)
            if m_dep:
                name = m_dep.group(1)
                require(name not in seen, f"Duplicate axiom output for {name} at line {lineno}")
                ax_raw = m_dep.group(2).strip()
                axioms = [a.strip() for a in ax_raw.split(",") if a.strip()] if ax_raw else []
                for ax in axioms:
                    require(ax in ALLOWED_AXIOMS, f"Forbidden axiom {ax!r} in {name} at line {lineno}")
                seen[name] = axioms
                continue
            raise RuntimeError(f"Unrecognized line in axiom log at line {lineno}: {line!r}")

    missing = [n for n in expected if n not in seen]
    extra = [n for n in seen if n not in expected_set]
    require(not missing, f"Missing theorems in axiom output: {missing}")
    require(not extra, f"Unexpected extra theorems in axiom output: {extra}")
    all_used = sorted({ax for axs in seen.values() for ax in axs})
    print(f"AXIOM_AUDIT_OK: {len(seen)}/{len(expected)} theorems audited; axioms={all_used}")


def main():
    require(len(sys.argv) == 3, "Usage: check_axioms_output.py <CheckAxioms.lean> <axioms_log_path>")
    check_axioms(sys.argv[1], sys.argv[2])


if __name__ == "__main__":
    main()
