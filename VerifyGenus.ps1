# Run from the project root with the pinned toolchain and Mathlib cache.
# If -Fresh is set, replace the in-place replay by an isolated rebuild + replay.
param(
  [switch]$Fresh,
  [switch]$Quick,
  [switch]$CheckFiles,
  [switch]$Controls,
  [switch]$Large,
  [ValidateRange(1,8)][int]$Workers = 2
)
$ErrorActionPreference = 'Stop'
$oldThreads = $env:LEAN_NUM_THREADS
$oldPath = $env:LEAN_PATH
$oldEncoding = $env:PYTHONUTF8
Push-Location -LiteralPath $PSScriptRoot
try {
  $env:LEAN_NUM_THREADS = '1'
  $env:PYTHONUTF8 = '1'
  lean --version
  if ($LASTEXITCODE -ne 0) { throw 'Lean toolchain unavailable' }
  $modules = @(Get-ChildItem -LiteralPath 'Schubert' -File -Filter '*.lean')
  $extras = @(Get-ChildItem -LiteralPath 'Gap' -File -Filter '*.lean')
  $sources = $modules + $extras + @(Get-Item -LiteralPath 'Gap.lean','Schubert.lean','Guide.lean','Audit.lean','GenusGuide.lean','GenusAudit.lean','checks/AllDependencies.lean')
  # Omit docstrings so ordinary English such as "admit a local chart" is ignored.
  # The Lean checker below also inspects imported theorem dependencies.
  $bad = foreach ($source in $sources) {
    $body = Get-Content -LiteralPath $source.FullName -Raw -Encoding UTF8
    $body = $body -creplace '(?s)/-.*?-/',' ' -creplace '(?m)--.*$',' '
    if ($body -cmatch '\b(sorry|admit|unsafe|native_decide)\b|(?m)^\s*(?:public\s+|private\s+)?axiom\s') {
      $source.FullName
    }
  }
  if ($bad) { $bad; throw 'Inspect source before continuing' }
  Write-Output "Scanned $($sources.Count) Lean source files."
  lake build
  if ($LASTEXITCODE -ne 0) { throw 'Lake build failed' }
  if ($env:OS -eq 'Windows_NT') {
    $search = @(lake env powershell -NoProfile -Command '$env:LEAN_PATH')
  } else {
    $search = @(lake env printenv LEAN_PATH)
  }
  if ($LASTEXITCODE -ne 0 -or $search.Count -ne 1 -or -not $search[0]) { throw 'Unable to read Lake search path' }
  $env:LEAN_PATH = $search[0].Trim()
  lean GenusGuide.lean > .lake/genus-guide.txt
  if ($LASTEXITCODE -ne 0) { Get-Content .lake/genus-guide.txt; throw 'Consumer failed' }
  $examples = @(Get-Content .lake/genus-guide.txt -Tail 6)
  $expected = @('(2, 1, 4)','(2, 0, 2)','(4, 1, 8)','(4, 1, 8)','(5, 1, 10)','(7, 7, 26)')
  if (($examples -join '/') -cne ($expected -join '/')) { throw 'Unexpected example results' }
  $examples
  $report = @(lean GenusAudit.lean)
  if ($LASTEXITCODE -ne 0) { $report; throw 'Dependency check failed' }
  $report | Set-Content -LiteralPath .lake/genus-dependencies.txt -Encoding utf8
  $count = @(Select-String -LiteralPath GenusAudit.lean -Pattern '^#print axioms ').Count
  $entries = @($report | Where-Object { $_ -match 'depends on axioms:|does not depend on any axioms' })
  if ($count -eq 0 -or $entries.Count -ne $count) { throw 'Unexpected number of dependency reports' }
  foreach ($entry in $entries) {
    if ($entry -match 'does not depend on any axioms$') { continue }
    if ($entry -notmatch 'depends on axioms: \[([^\]]+)\]$') { throw "Unexpected dependency list in $entry" }
    foreach ($name in ($Matches[1] -split ', ')) {
      if ($name -cnotin @('propext','Classical.choice','Quot.sound')) { throw "Unexpected dependency in $entry" }
    }
  }
  Write-Output "Checked $count explicit dependency lists."
  lean checks/AllDependencies.lean
  if ($LASTEXITCODE -ne 0) { throw 'Transitive dependency check failed' }
  if ($Quick -and $Fresh) { throw 'Choose either -Quick or -Fresh' }
  if ($Quick) {
    Write-Output 'Quick mode skips kernel replay. The default mode includes it.'
  } elseif ($Fresh) {
    python -B checks/fresh_genus.py --workers $Workers
    if ($LASTEXITCODE -ne 0) { throw 'Isolated source build or kernel replay failed' }
  } else {
    $requested = @('Schubert') + @($modules | ForEach-Object { 'Schubert.'+$_.BaseName })
    $requested += @('Gap') + @($extras | ForEach-Object { 'Gap.'+$_.BaseName })
    $replay = @(lean --run checks/ReplayProject.lean Gap)
    if ($LASTEXITCODE -ne 0) { $replay; throw 'Kernel replay failed' }
    $replay | Set-Content -LiteralPath .lake/genus-replay.txt -Encoding utf8
    $names = @($replay | ForEach-Object { if ($_ -cmatch '^replayed (\S+) [0-9]+$') { $Matches[1] } })
    if ($names.Count -ne $requested.Count -or (Compare-Object $requested $names -CaseSensitive)) {
      throw 'Mismatch between the modules on disk and the replayed modules'
    }
    $replay[-1]
  }
  if ($CheckFiles) {
    lean checks/ReplayGenus.lean
    if ($LASTEXITCODE -ne 0) { throw 'Individual replay failed' }
  }
  if ($Controls -or $Large) {
    foreach ($control in @('pencil','branch_euler','branch_geometry','branch_deletion','branch_order')) {
      $options = @()
      if ($Large -and $control -eq 'branch_order') { $options += '--large' }
      python -B "checks/$control.py" @options
      if ($LASTEXITCODE -ne 0) { throw "Control failed in $control.py" }
    }
  }
} finally {
  $env:LEAN_NUM_THREADS = $oldThreads
  $env:LEAN_PATH = $oldPath
  $env:PYTHONUTF8 = $oldEncoding
  Pop-Location
}
