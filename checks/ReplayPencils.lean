import LeanChecker

/-!
Call the toolchain's own replayFromImports on each pencil module.
The explicit list of module names comes from the source directory.
This skips the CLI's repeated full search-path scan per command-line name.
Run with lake env lean checks/ReplayPencils.lean after lake build.
-/

open Lean

#eval show IO Unit from do
  let mut names : Array Name := #[]
  for item in (← (System.FilePath.mk "Schubert").readDir) do
    let file := item.fileName
    if file.startsWith "Pen" && file.endsWith ".lean" && file != "Pencil.lean" then
      names := names.push ("Schubert." ++ (file.dropEnd 5).toString).toName
  if names.size != 96 then throw (IO.userError s!"unexpected module count {names.size}")
  for n in names do
    replayFromImports n
    IO.println s!"replayed {n}"
    (← IO.getStdout).flush
  IO.println s!"Passed {names.size} individual replays"
