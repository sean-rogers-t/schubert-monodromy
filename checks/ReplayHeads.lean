import LeanChecker

/-!
Run the toolchain's replayFromImports on the main results and the quantitative comparison.
Usage after lake build: lake env lean checks/ReplayHeads.lean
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
  let focus : Array Name := #[`Schubert.BGenTheorem,
    `Schubert.BGenFinal,
    `Schubert.BDiffGenus,
    `Schubert.BGenEuler,
    `Schubert.BKPTheorem,
    `Schubert.BKPMinimal,
    `Gap.Apply,
    `Gap.Bound,
    `Gap.Corner,
    `Gap.Prefix,
    `Gap.Rec,
    `Gap.Sum,
    `Gap]
  for n in focus do
    unless names.contains n do throw <| IO.userError s!"Unknown module {n}"
    replayFromImports n
    IO.println s!"replayed {n}"
    (← IO.getStdout).flush
  IO.println s!"Passed {focus.size} focused replays"
