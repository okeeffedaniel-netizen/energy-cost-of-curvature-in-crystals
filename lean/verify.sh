#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
lake_bin="${LAKE:-lake}"
mkdir -p evidence
"$lake_bin" env lean --version 2>&1 | tee evidence/version.txt
"$lake_bin" build CrystalLean 2>&1 | tee evidence/build.txt
"$lake_bin" env lean Audit.lean 2>&1 | tee evidence/axioms.txt
"$lake_bin" env leanchecker -v CrystalLean 2>&1 | tee evidence/replay.txt
python3 declarations.py
"$lake_bin" env lean Inspect10.lean > evidence/Theorem10.txt
"$lake_bin" env lean Trace10.lean > evidence/Trace10.txt
"$lake_bin" env lean Inspect11.lean > evidence/Theorem11.txt
"$lake_bin" env lean Trace11.lean > evidence/Trace11.txt
"$lake_bin" env lean InspectFaces.lean > evidence/Lemma10_5.txt
python3 check_angles.py > evidence/angles.txt
printf '%s\n' 'All checks completed successfully.'
