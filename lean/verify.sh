#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"

if ! command -v lake >/dev/null 2>&1 && [ -d "${HOME}/.elan/bin" ]; then
  export PATH="${HOME}/.elan/bin:${PATH}"
fi

echo "==> [1/2] Strict build of the IsingDfinite library"
lake build --wfail --no-ansi

audits=(
  Stage1Audit.lean
  Stage1RepairAudit.lean
  Stage2CAudit.lean
  PhaseAAudit.lean
  Stage2EAudit.lean
  Stage3Audit.lean
  Stage4Audit.lean
)

echo "==> [2/2] Checking ${#audits[@]} audit files with -DwarningAsError=true"
for audit in "${audits[@]}"; do
  echo "--- ${audit} ---"
  lake env lean -DwarningAsError=true "${audit}"
done

echo "ALL LEAN STRICT BUILDS AND AUDIT SCRIPTS PASSED."
