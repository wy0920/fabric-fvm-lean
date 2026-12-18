param([Parameter(Mandatory=$true)][string]$File)
# Unicode-aware binder census for a theorem1 wrapper.
# Counts every binder of the form (h... : ...), including Unicode-named ones
# such as hΔt and hδT1 (which an ASCII-only regex misses).
$text = [IO.File]::ReadAllText($File)
$start = $text.IndexOf('theorem theorem1_')
if ($start -lt 0) { throw 'theorem theorem1_ not found' }
$end = $text.IndexOf(':= by', $start)
if ($end -lt 0) { throw ':= by not found' }
$sig = $text.Substring($start, $end - $start)
$names = @()
foreach ($m in [regex]::Matches($sig, '\((h[^\s:]+)\s*:')) { $names += [string]$m.Groups[1].Value }
$dups = $names | Group-Object | Where-Object Count -gt 1
Write-Output ("binder_count=" + $names.Count)
Write-Output ("unique_count=" + ($names | Sort-Object -Unique).Count)
if ($dups) { Write-Output ('DUPLICATES: ' + (($dups | ForEach-Object Name) -join ', ')) }
$nonAscii = $names | Where-Object { $_ -match '[^\x00-\x7F]' }
if ($nonAscii) { Write-Output ('non_ascii_names=' + ($nonAscii -join ', ')) }