#!/usr/bin/env bash
# One build request covers all selected intermediate stages.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
case "${1:-local}" in
  local)      target=Packing ;;
  kepler)     target=ViaKepler ;;
  banks)      target=ViaBanks ;;
  tsk|full)   target=PairViaTsk ;;
  *) echo "Usage: bash RunAudit.sh [local|kepler|banks|tsk|full]" >&2; exit 2 ;;
esac
targets=(Packing)
if [[ $target != Packing ]]; then targets+=("$target"); fi
lake build "${targets[@]}"
lake env bash -euo pipefail -s -- "$target" <<'AUDIT'
  lean Audit.lean
  lean AuditKernel.lean
  lean AuditStatements.lean
  lean Tables.lean
  replay=(Packing)
  if [[ $1 != Packing ]]; then
    lean AuditKepler.lean
    replay+=(ViaKepler)
  fi
  if [[ $1 == ViaBanks || $1 == PairViaTsk ]]; then
    lean AuditBanks.lean
    replay+=(ViaBanks)
  fi
  if [[ $1 == PairViaTsk ]]; then
    lean AuditPair.lean
    lean AuditTsk.lean
    replay+=(ViaTsk PairViaTsk)
  fi
  LEAN_NUM_THREADS=1 leanchecker --verbose "${replay[@]}"
AUDIT
if [[ ${1:-} == full ]]; then bash VerifyFull.sh; fi
