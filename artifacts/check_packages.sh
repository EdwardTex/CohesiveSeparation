#!/usr/bin/env bash
# Extract and run the selected standalone archives. No public checkout is needed by their scripts.
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
python3 -B artifacts/package.py "$work" "$@"
for archive in "$work"/*.zip; do
  dest="${archive%.zip}"
  printf '\nChecking %s\n' "$(basename "$archive")"
  python3 -m zipfile -e "$archive" "$dest"
  (
    cd "$dest"
    sha256sum --check --quiet SHA256SUMS
    bash run.sh
    bash scripts/check.sh
  )
done
