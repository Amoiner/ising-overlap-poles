#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"

if ! command -v lake >/dev/null 2>&1 && [ -d "${HOME}/.elan/bin" ]; then
  export PATH="${HOME}/.elan/bin:${PATH}"
fi

echo "==> [1/3] Strict build of default mainline library (IsingDfinite)"
lake build --wfail --no-ansi

echo "==> [2/3] Strict build of Stage 4 partial module (IsingDfinite.KaufmanFermions)"
lake build --wfail --no-ansi IsingDfinite.KaufmanFermions

audits=(
  Stage1Audit.lean
  Stage1RepairAudit.lean
  Stage2CAudit.lean
  PhaseAAudit.lean
  Stage2EAudit.lean
  Stage3Audit.lean
  Stage4Audit.lean
)

echo "==> [3/3] Checking ${#audits[@]} audit files with -DwarningAsError=true"
for audit in "${audits[@]}"; do
  echo "--- ${audit} ---"
  lake env lean -DwarningAsError=true "${audit}"
done

echo "ALL LEAN STRICT BUILDS AND AUDIT SCRIPTS PASSED."
