$ErrorActionPreference = 'Stop'

Push-Location $PSScriptRoot
try {
    if (-not (Get-Command lake -ErrorAction SilentlyContinue)) {
        $elanBin = Join-Path $env:USERPROFILE '.elan\bin'
        if (Test-Path $elanBin) {
            $env:PATH = "$elanBin;$env:PATH"
        }
    }

    Write-Host '==> [1/3] Strict build of default mainline library (IsingDfinite)' -ForegroundColor Cyan
    lake build --wfail --no-ansi
    if ($LASTEXITCODE -ne 0) { throw "lake build --wfail failed with exit code $LASTEXITCODE" }

    Write-Host '==> [2/3] Strict build of Stage 4 partial module (IsingDfinite.KaufmanFermions)' -ForegroundColor Cyan
    lake build --wfail --no-ansi IsingDfinite.KaufmanFermions
    if ($LASTEXITCODE -ne 0) { throw "lake build --wfail IsingDfinite.KaufmanFermions failed with exit code $LASTEXITCODE" }

    $audits = @(
        'Stage1Audit.lean',
        'Stage1RepairAudit.lean',
        'Stage2CAudit.lean',
        'PhaseAAudit.lean',
        'Stage2EAudit.lean',
        'Stage3Audit.lean',
        'Stage4Audit.lean'
    )

    Write-Host "==> [3/3] Checking $($audits.Count) audit files with -DwarningAsError=true" -ForegroundColor Cyan
    foreach ($audit in $audits) {
        Write-Host "--- $audit ---" -ForegroundColor Yellow
        lake env lean -DwarningAsError=true $audit
        if ($LASTEXITCODE -ne 0) { throw "$audit failed with exit code $LASTEXITCODE" }
    }

    Write-Host 'ALL LEAN STRICT BUILDS AND AUDIT SCRIPTS PASSED.' -ForegroundColor Green
}
finally {
    Pop-Location
}
