# Run from PowerShell in the project root after fetching the mathlib cache.
$ErrorActionPreference = 'Stop'
Push-Location -LiteralPath $PSScriptRoot
$previousThreads = $env:LEAN_NUM_THREADS
try {
  $env:LEAN_NUM_THREADS = '2'
  lean --version
  if ($LASTEXITCODE -ne 0) { throw 'Lean toolchain unavailable' }
  $modules = @(Get-ChildItem -LiteralPath 'Schubert' -File -Filter '*.lean')
  $sources = $modules + @(Get-Item -LiteralPath 'Schubert.lean','Guide.lean','Audit.lean')
  # Ignore docstrings and line comments in this initial source scan.
  $bad = foreach ($source in $sources) {
    $body = Get-Content -LiteralPath $source.FullName -Raw -Encoding UTF8
    $body = $body -creplace '(?s)/-.*?-/',' ' -creplace '(?m)--.*$',' '
    if ($body -cmatch '\b(sorry|admit|unsafe|native_decide)\b|(?m)^\s*(?:public\s+|private\s+)?axiom\s') {
      $source.FullName
    }
  }
  if ($bad) { $bad; throw 'Inspect declarations before continuing' }
  Write-Output "Scanned $($sources.Count) Lean source files."
  lake build
  if ($LASTEXITCODE -ne 0) { throw 'Lake build failed' }
  lake env lean Guide.lean > .lake/guide-log.txt
  if ($LASTEXITCODE -ne 0) { Get-Content .lake/guide-log.txt; throw 'Guide failed' }
  Write-Output 'Guide.lean checked successfully.'
  $report = @(lake env lean Audit.lean)
  if ($LASTEXITCODE -ne 0) { $report; throw 'Axiom check failed' }
  $report
  $count = @(Select-String -LiteralPath Audit.lean -Pattern '^#print axioms ').Count
  $entries = @($report | Where-Object { $_ -match 'depends on axioms:|does not depend on any axioms' })
  if ($count -eq 0 -or $entries.Count -ne $count) { throw 'Unexpected number of axiom reports' }
  foreach ($entry in $entries) {
    if ($entry -match 'does not depend on any axioms$') { continue }
    if ($entry -notmatch 'depends on axioms: \[([^\]]+)\]$') {
      throw "Unexpected dependency list in $entry"
    }
    foreach ($name in ($Matches[1] -split ', ')) {
      if ($name -cnotin @('propext','Classical.choice','Quot.sound')) {
        throw "Unexpected dependency in $entry"
      }
    }
  }
  Write-Output "Checked $count dependency lists."
  lake env leanchecker --verbose Schubert
  if ($LASTEXITCODE -ne 0) { throw 'Kernel replay failed' }
  Write-Output 'Kernel replay passed for Schubert.'
} finally {
  $env:LEAN_NUM_THREADS = $previousThreads
  Pop-Location
}
