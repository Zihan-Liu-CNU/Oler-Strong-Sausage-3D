#!/usr/bin/env bash
# Lake may reuse compiled dependencies. Always rerun both audits and kernel replay.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
out=.lake/liu-audit
mkdir -p "$out"
rm -f "$out/complete"
echo "Building Complete. See $out/Complete.log for progress."
if ! lake build Complete >"$out/Complete.log" 2>&1; then
  tail -60 "$out/Complete.log" >&2
  exit 1
fi
lake env bash -euo pipefail <<'VERIFY'
  out=.lake/liu-audit
  if ! lean AuditComplete.lean >"$out/AuditComplete.txt" 2>&1; then
    cat "$out/AuditComplete.txt" >&2
    exit 1
  fi
  lean CheckAB.lean 2>&1 | tee "$out/CheckAB.txt"
  if grep -Fq sorryAx "$out/AuditComplete.txt" "$out/CheckAB.txt"; then
    echo "The audit detected sorryAx." >&2
    exit 1
  fi
  for n in Liu.Link.both Liu.Paper.linear_oler Oler.weighted_kissing Oler.saturated_scores Liu.Paper.strong_sausage Liu.Paper.finite_local_balance Liu.Paper.atlas Liu.Paper.rim_system; do
    grep -Fq "'$n' depends on axioms" "$out/AuditComplete.txt" || {
      echo "Missing axiom report for $n." >&2
      exit 1
    }
  done
  grep -F "'Liu.Link.both' depends on axioms" "$out/AuditComplete.txt"
  LEAN_NUM_THREADS=1 leanchecker --verbose Complete 2>&1 | tee "$out/Complete-replay.txt"
  grep -Fxq "replaying Complete" "$out/Complete-replay.txt"
VERIFY
echo "PASS  Theorems A and B, upstream dependencies and Complete replay." | tee "$out/complete"
