import LeanChecker

/-!
Run the toolchain's replayFromImports on all new modules.
Usage after lake build: lake env lean checks/ReplayGenus.lean
-/

open Lean

#eval show IO Unit from do
  let families := ["BAlt","BCell","BCut","BDet","BDiff","BEval","BForm","BGen",
    "BHol","BKP","BVal"]
  let mut names : Array Name := #[]
  for item in (← (System.FilePath.mk "Schubert").readDir) do
    let file := item.fileName
    if file.endsWith ".lean" && families.any (fun p => file.startsWith p) then
      names := names.push ("Schubert." ++ (file.dropEnd 5).toString).toName
  names := names.push `Gap
  for item in (← (System.FilePath.mk "Gap").readDir) do
    let file := item.fileName
    if file.endsWith ".lean" then
      names := names.push ("Gap." ++ (file.dropEnd 5).toString).toName
  if names.size != 179 then throw (IO.userError s!"unexpected module count {names.size}")
  IO.FS.withFile ".lake/genus-individual-progress.txt" .write fun trace => do
    for n in names do
      replayFromImports n
      trace.putStrLn s!"replayed {n}"
      trace.flush
      IO.println s!"replayed {n}"
  IO.println s!"Passed {names.size} individual replays"
