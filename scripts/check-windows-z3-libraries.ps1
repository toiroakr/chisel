# Runs z3.exe until it waits for input and reads which file each library was loaded from.
param([Parameter(Mandatory)][string]$Binary)
$ErrorActionPreference = "Stop"
$directory = Split-Path -Parent (Resolve-Path $Binary)
$start = [Diagnostics.ProcessStartInfo]::new((Resolve-Path $Binary).Path, "-in -smt2")
$start.RedirectStandardInput = $true
$start.RedirectStandardOutput = $true
$start.UseShellExecute = $false
$process = [Diagnostics.Process]::Start($start)
try {
  # An answer shows that every library is loaded.
  $process.StandardInput.WriteLine("(assert false)(check-sat)")
  $process.StandardInput.Flush()
  $answer = $process.StandardOutput.ReadLine()
  if ($answer -ne "unsat") { throw "Unexpected Z3 answer: $answer" }
  $process.Refresh()
  $modules = @($process.Modules | ForEach-Object { $_.FileName })
} finally {
  if (-not $process.HasExited) { $process.Kill() }
}
$modules | Sort-Object | ForEach-Object { Write-Output $_ }
$cached = @(Get-ChildItem $directory -Filter *.dll | ForEach-Object { $_.Name })
if ($cached.Count -eq 0) { throw "No library is kept beside $Binary" }
foreach ($name in $cached) {
  if ($modules -notcontains (Join-Path $directory $name)) { throw "$name was not loaded from $directory" }
}
$system = Join-Path $env:SystemRoot "System32"
foreach ($module in $modules) {
  if ((Split-Path -Parent $module) -eq $directory) { continue }
  $name = Split-Path -Leaf $module
  if ($name -match "^(msvcp|vcruntime|concrt|vcomp)\d") { throw "Visual C++ runtime loaded from outside the cache: $module" }
  if (-not $module.StartsWith($system, [StringComparison]::OrdinalIgnoreCase)) { throw "Library loaded from outside Windows: $module" }
}
Write-Output "Every Visual C++ library came from $directory"
