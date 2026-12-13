#!/usr/bin/env bash
# Run from a checkout after Lake has resolved the pinned dependencies.
set -euo pipefail
ROOT="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"
command -v lake >/dev/null
command -v lean >/dev/null
lean --version
lake build RequestProject
lake env lean RequestProject/AxiomCheck.lean > axioms.log
lake env lean RequestProject/Main.lean
python3 - <<'PY'
from pathlib import Path
import re
import sys

allowed = {"propext", "Classical.choice", "Quot.sound"}
entries = []
for raw in Path("axioms.log").read_text().splitlines():
    ln = raw.strip()
    if not ln:
        continue
    if entries and "[" in entries[-1] and not entries[-1].endswith("]"):
        entries[-1] += " " + ln
    else:
        entries.append(ln)

count = 0
bad = False
for ln in entries:
    m_none = re.match(r"^'([^']+)' does not depend on any axioms$", ln)
    if m_none:
        count += 1
        continue
    m_ax = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", ln)
    if m_ax:
        count += 1
        axs = {a.strip() for a in m_ax.group(2).split(",") if a.strip()}
        extra = axs - allowed
        if extra:
            print(f"UNEXPECTED AXIOMS for {m_ax.group(1)}: {sorted(extra)}", file=sys.stderr)
            bad = True
        continue
    print(f"UNEXPECTED LOG LINE: {ln}", file=sys.stderr)
    bad = True

if count != 404:
    print(f"Expected 404 declarations, found {count}", file=sys.stderr)
    bad = True

if bad:
    sys.exit(1)

print("PASS: 404 declarations audited; every declaration uses only a subset of {propext, Classical.choice, Quot.sound}.")
PY
if grep -E 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler' axioms.log; then
  echo 'Forbidden axiom in log.' >&2
  exit 1
fi
rm -f axioms.log
printf '%s\n' 'PASS: consumer import and full 404-declaration axiom audit.'
