#!/usr/bin/env bash
# Optional download of the precompiled Mathlib dependency closure.
set -euo pipefail
cd "$(dirname "$0")"
modules=()
while IFS= read -r m; do
  modules+=("$m")
done < <(awk '$1=="public" && $2=="import" && $3 ~ /^Mathlib[.]/ {print $3}' CrystalLean/*.lean | LC_ALL=C sort -u)
test "${#modules[@]}" -gt 0
"${LAKE:-lake}" exe cache get "${modules[@]}"
