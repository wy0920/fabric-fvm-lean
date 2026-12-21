param([switch]$SkipBuild)

# Verify the final Lean development: build, source scan, and axiom audit.
# Run from anywhere:  pwsh scripts/verify.ps1

$ErrorActionPreference = 'Continue'
$root = Split-Path -Parent $PSScriptRoot
$fvm = Join-Path $root 'fvm_new'
$lake = Join-Path $env:USERPROFILE '.elan\bin\lake.exe'

Push-Location $fvm
try {
    if (-not $SkipBuild) {
        $buildLog = Join-Path $fvm 'verify_build.log'
        & $lake build FVMNew *> $buildLog
        if ($LASTEXITCODE -ne 0) {
            Get-Content $buildLog -Tail 20
            Write-Output 'BUILD_FAILED'
            exit 4
        }
        Get-Content $buildLog | Select-String 'Build completed successfully' | Select-Object -Last 1 | ForEach-Object { Write-Output $_.Line }
        Remove-Item $buildLog -ErrorAction SilentlyContinue
    }

    $leanFiles = @()
    $leanFiles += @(Get-ChildItem -LiteralPath (Join-Path $fvm 'FVM') -Filter '*.lean' -File -Recurse | ForEach-Object { $_.FullName })
    $leanFiles += @(Get-ChildItem -LiteralPath (Join-Path $fvm 'FVMNew') -Filter '*.lean' -File -Recurse | ForEach-Object { $_.FullName })
    $theoremCount = @(Select-String -Path $leanFiles -Pattern '^theorem\s').Count
    $sorryCount = @(Select-String -Path $leanFiles -Pattern '\bsorry\b').Count
    $axiomCount = @(Select-String -Path $leanFiles -Pattern '^\s*axiom\s').Count
    $unsafeCount = @(Select-String -Path $leanFiles -Pattern '\b(admit|unsafe|implemented_by|native_decide)\b').Count
    Write-Output ("lean_files=" + $leanFiles.Count + " theorems=" + $theoremCount + " sorry=" + $sorryCount + " custom_axioms=" + $axiomCount + " other_placeholders=" + $unsafeCount)
    if ($sorryCount -ne 0 -or $axiomCount -ne 0 -or $unsafeCount -ne 0) { exit 3 }

    $auditLog = Join-Path $fvm 'verify_axioms.log'
    & $lake env lean Stage0Audit.lean *> $auditLog
    if ($LASTEXITCODE -ne 0) { Write-Output 'AXIOM_AUDIT_FAILED'; exit 5 }
    $auditOut = @(Get-Content $auditLog)
    $axiomReports = @($auditOut | Where-Object { $_ -match 'depends on axioms:' })
    $unknownReports = @($auditOut | Where-Object { $_ -match '^Unknown identifier' })
    Write-Output ("axiom_reports=" + $axiomReports.Count + " unknown_identifiers=" + $unknownReports.Count)
    foreach ($line in $axiomReports) { Write-Output $line }
    if ($axiomReports.Count -ne 15) { Write-Output 'AXIOM_REPORT_COUNT_MISMATCH'; exit 5 }
    if ($unknownReports.Count -ne 0) { Write-Output 'UNKNOWN_IDENTIFIER'; exit 5 }
    if ($axiomReports | Where-Object { $_ -notmatch '\[propext, Classical.choice, Quot.sound\]\s*$' }) {
        Write-Output 'UNEXPECTED_AXIOMS'; exit 5
    }
    Write-Output 'OK'
} finally {
    Pop-Location
    Remove-Item (Join-Path $fvm 'verify_axioms.log') -ErrorAction SilentlyContinue
    Remove-Item (Join-Path $fvm 'verify_build.log') -ErrorAction SilentlyContinue
}
