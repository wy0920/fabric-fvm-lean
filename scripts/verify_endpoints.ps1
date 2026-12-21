param([switch]$SkipBuild, [switch]$SkipAxioms)

# Historical endpoint audit for FVMNew, followed by the E2E Stage0 audit.
# Run from anywhere:  pwsh scripts/verify_endpoints.ps1

$ErrorActionPreference = 'Continue'
$root = Split-Path -Parent $PSScriptRoot
$fvm = Join-Path $root 'fvm_new'
$audit = Join-Path $PSScriptRoot 'audit_binder_count.ps1'

$wrappers = @(
    @{ Name = 'red36 (main, 96)'; File = 'FVMNew/Theorem1AllSlotsNoH7H6T2H4H3H5H1H2TseqH2VarRed36.lean'; Expected = 96 },
    @{ Name = 'M>=2 (93)'; File = 'FVMNew/Theorem1TwoLe.lean'; Expected = 93 },
    @{ Name = 'M>=2,D2!=0 (93)'; File = 'FVMNew/Theorem1TwoLeD2ne.lean'; Expected = 93 },
    @{ Name = 'M=1 (89)'; File = 'FVMNew/Theorem1OneLe.lean'; Expected = 89 },
    @{ Name = 'M=1,D2!=0 (89)'; File = 'FVMNew/Theorem1OneLeD2ne.lean'; Expected = 89 },
    @{ Name = 'M=1 sampledG2 (79)'; File = 'FVMNew/Theorem1OneSampledG2.lean'; Expected = 79 },
    @{ Name = 'sampledG2,D2!=0 (85)'; File = 'FVMNew/Theorem1SampledG2D2ne.lean'; Expected = 85 },
    @{ Name = 'M=1 sampledG2,D2!=0 (79)'; File = 'FVMNew/Theorem1OneSampledG2D2ne.lean'; Expected = 79 },
    @{ Name = 'D2!=0 main-like (96)'; File = 'FVMNew/Theorem1Red36D2ne.lean'; Expected = 96 },
    @{ Name = 'sampledG2 conditional (85)'; File = 'FVMNew/Theorem1SampledG2.lean'; Expected = 85 },
    @{ Name = 'sampledG2Family conditional (75)'; File = 'FVMNew/Theorem1SampledG2Family.lean'; Expected = 75 },
    @{ Name = 'sampledG2Family,D2!=0 conditional (74)'; File = 'FVMNew/Theorem1SampledG2FamilyD2ne.lean'; Expected = 74 },
    @{ Name = 'sampledG2Core conditional (75)'; File = 'FVMNew/Theorem1SampledG2Core.lean'; Expected = 75 },
    @{ Name = 'sampledG2Core,D2!=0 conditional (74)'; File = 'FVMNew/Theorem1SampledG2CoreD2ne.lean'; Expected = 74 }
)

foreach ($w in $wrappers) {
    $path = Join-Path $fvm $w.File
    Write-Output ("=== " + $w.Name + " :: " + $w.File)
    $out = & $audit -File $path
    $out | ForEach-Object { Write-Output $_ }
    $count = [int](($out | Where-Object { $_ -match '^binder_count=' }) -replace '^binder_count=', '')
    if ($count -ne $w.Expected) { Write-Output ("EXPECTED " + $w.Expected + " GOT " + $count); exit 2 }
}

$leanFiles = @(Get-ChildItem -LiteralPath (Join-Path $fvm 'FVMNew') -Filter '*.lean' -File -Recurse | ForEach-Object { $_.FullName })
$theoremCount = @(Select-String -Path $leanFiles -Pattern '^theorem\s').Count
$sorryCount = @(Select-String -Path $leanFiles -Pattern '\bsorry\b').Count
$axiomCount = @(Select-String -Path $leanFiles -Pattern '^\s*axiom\s').Count
$unsafeCount = @(Select-String -Path $leanFiles -Pattern '\b(admit|unsafe|implemented_by|native_decide)\b').Count
Write-Output ("theorems=" + $theoremCount + " sorry=" + $sorryCount + " custom_axioms=" + $axiomCount + " other_placeholders=" + $unsafeCount)
if ($sorryCount -ne 0 -or $axiomCount -ne 0 -or $unsafeCount -ne 0) { exit 3 }

$aliases = @(
    'FVMNew.theorem1_endpoint',
    'FVMNew.theorem1_endpoint_of_two_le',
    'FVMNew.theorem1_endpoint_of_two_le_D2_ne_zero',
    'FVMNew.theorem1_endpoint_of_eq_one',
    'FVMNew.theorem1_endpoint_of_eq_one_D2_ne_zero',
    'FVMNew.theorem1_endpoint_of_eq_one_sampledG2',
    'FVMNew.theorem1_endpoint_of_sampledG2_D2_ne_zero',
    'FVMNew.theorem1_endpoint_of_eq_one_sampledG2_D2_ne_zero',
    'FVMNew.theorem1_endpoint_D2_ne_zero',
    'FVMNew.theorem1_endpoint_of_sampledG2',
    'FVMNew.theorem1_endpoint_of_sampledG2Family',
    'FVMNew.theorem1_endpoint_of_sampledG2Family_D2_ne_zero',
    'FVMNew.theorem1_endpoint_of_sampledG2Core',
    'FVMNew.theorem1_endpoint_of_sampledG2Core_D2_ne_zero'
)

if (-not $SkipAxioms) {
    $tmpLean = Join-Path $fvm 'tmp_verify_axioms.lean'
    $axLog = Join-Path $fvm 'tmp_verify_axioms.log'
    $lines = @('import FVMNew')
    foreach ($a in $aliases) { $lines += ('#print axioms ' + $a) }
    [IO.File]::WriteAllText($tmpLean, (($lines -join "`n") + "`n"), [Text.UTF8Encoding]::new($false))
    Push-Location $fvm
    try {
        & (Join-Path $env:USERPROFILE '.elan\bin\lake.exe') env lean $tmpLean *> $axLog
        if ($LASTEXITCODE -ne 0) { Write-Output 'AXIOM_CHECK_FAILED'; exit 5 }
        $axOut = Get-Content $axLog | Where-Object { $_ -match 'depends on axioms' }
        if ($axOut.Count -ne $aliases.Count) { Write-Output ('AXIOM_COUNT_MISMATCH ' + $axOut.Count); exit 5 }
        foreach ($line in $axOut) { Write-Output $line }
        if ($axOut | Where-Object { $_ -notmatch '\[propext, Classical.choice, Quot.sound\]' }) {
            Write-Output 'UNEXPECTED_AXIOMS'; exit 5
        }
    } finally {
        Pop-Location
        Remove-Item $tmpLean, $axLog -ErrorAction SilentlyContinue
    }
}

if (-not $SkipAxioms) {
    $e2eLog = Join-Path $fvm 'tmp_verify_stage0.log'
    Push-Location $fvm
    try {
        & (Join-Path $env:USERPROFILE '.elan\bin\lake.exe') env lean Stage0Audit.lean *> $e2eLog
        if ($LASTEXITCODE -ne 0) { Write-Output 'E2E_AUDIT_FAILED'; exit 5 }
        $e2eOut = @(Get-Content $e2eLog)
        $e2eAxioms = @($e2eOut | Where-Object { $_ -match 'depends on axioms:' })
        $e2eUnknown = @($e2eOut | Where-Object { $_ -match '^Unknown identifier' })
        Write-Output ("E2E_axiom_reports=" + $e2eAxioms.Count + " expected_negative_checks=" + $e2eUnknown.Count)
        if ($e2eAxioms.Count -eq 0) { Write-Output 'E2E_AXIOM_REPORTS_MISSING'; exit 5 }
        foreach ($line in $e2eAxioms) { Write-Output $line }
        if ($e2eAxioms | Where-Object { $_ -notmatch '\[propext, Classical.choice, Quot.sound\]\s*$' }) {
            Write-Output 'UNEXPECTED_E2E_AXIOMS'; exit 5
        }
        if ($e2eUnknown.Count -ne 3) {
            Write-Output ('E2E_NEGATIVE_CHECK_COUNT_MISMATCH ' + $e2eUnknown.Count); exit 5
        }
    } finally {
        Pop-Location
        Remove-Item $e2eLog -ErrorAction SilentlyContinue
    }
}

if (-not $SkipBuild) {
    Push-Location $fvm
    try {
        $log = Join-Path $fvm 'build_verify.log'
        & (Join-Path $env:USERPROFILE '.elan\bin\lake.exe') build *> $log
        if ($LASTEXITCODE -ne 0) { Write-Output 'LAKE_BUILD_FAILED'; exit 4 }
        Get-Content $log -Tail 1
    } finally { Pop-Location }
}
Write-Output 'OK'
