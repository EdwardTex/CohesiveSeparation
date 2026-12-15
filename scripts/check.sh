#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lean --version
lake build
if grep -nE '\b(sorry|admit|axiom|native_decide)\b' ./*.lean Lean/*/*.lean scripts/*.lean; then
  exit 1
fi
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
lake env lean Audit.lean | tee "$tmp"
python3 - "$tmp" <<'PY'
from pathlib import Path
import sys,re
want = re.findall(r"^#print axioms (\S+)",Path("Audit.lean").read_text(),re.M)
out = Path(sys.argv[1]).read_text()
for name in want:
    m = re.search(r"^'"+re.escape(name)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",out,re.M)
    if m is None: sys.exit(f"Missing declaration: {name}")
    used=set((m[1] or "").split(", "))-{""}
    forbidden=used-{"propext","Classical.choice","Quot.sound"}
    if forbidden: sys.exit(f"Unexpected axioms for {name}: {forbidden}")
print(f"PASS. {len(want)} declarations checked.")
PY
