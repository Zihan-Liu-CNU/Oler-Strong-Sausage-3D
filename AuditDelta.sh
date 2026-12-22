#!/usr/bin/env bash
# Replay the six modules of the layer argument and the selected upstream sample.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
mapfile -t layers < verification/layer-modules.txt
mapfile -t upstream < verification/upstream-sample.txt
[[ ${#layers[@]} = 6 && ${#upstream[@]} = 14 ]]
lake build Packing PairViaTsk "${upstream[@]/#/+}"
lake env bash -euo pipefail -s -- "${layers[@]}" PairViaTsk "${upstream[@]}" <<'AUDIT'
  lean AuditPair.lean
  lean AuditKernel.lean
  lean AuditStatements.lean
  LEAN_NUM_THREADS=1 leanchecker --verbose "$@"
AUDIT
