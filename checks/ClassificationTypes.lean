import checks.ClassificationConsumer

/- Traverse the type separately from the proof. Include the old conditional
lemma as a positive control. Imported packages were built before any of the
project declarations, so only local modules can reach the rank condition. -/
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let ker := env.checked.get
  let localRoots := [`ThreeGlobal,`ThreeBridge,`ThreeFlags,`ThreeTest,`ThreePlane,
    `ThreeCover,`Schubert,`checks]
  let control := ``ThreePlane.Place.schubert_full_of_rank
  let realize := ``ThreePlane.Exchange.Realize.realize_both
  let pureTypes := [``OrdinarySchubert.forward,``OrdinarySchubert.classification]
  let endpoints := [control, realize, ``ThreePlane.Exchange.Problem.full,
    ``ThreePlane.Place.schubert_full, ``ThreePlane.Place.schubert_occurs_iff,
    ``ThreePlane.Place.schubert_classification, ``OrdinarySchubert.incidence,
    ``OrdinarySchubert.incidence_classification] ++ pureTypes
  for root in endpoints do
    let some ci := ker.find? root | throwError "Missing theorem {root}"
    unless ci.isTheorem do throwError "Not a theorem {root}"
    for onlyType in [true, false] do
      let mut todo := if onlyType then ci.type.getUsedConstants else ci.getUsedConstantsAsSet.toList.toArray
      let mut seen : NameSet := {}
      while let some n := todo.back? do
        todo := todo.pop
        if seen.contains n then continue
        if let some i := env.getModuleIdxFor? n then
          let src := env.header.moduleNames[i.toNat]!
          unless localRoots.any (·.isPrefixOf src) do continue
          if onlyType && pureTypes.contains root && src != `checks.ClassificationStatement then
            throwError "Extra project definition {n} from {src} in the statement of {root}"
        else if onlyType && pureTypes.contains root then
          throwError "Unexpected local definition {n} in the statement of {root}"
        seen := seen.insert n
        let some d := ker.find? n | throwError "Missing dependency {n}"
        for k in d.getUsedConstantsAsSet do
          unless seen.contains k do todo := todo.push k
      let prop := seen.contains ``ThreePlane.Exchange.RankConstruction
      let proof := seen.contains ``ThreePlane.Exchange.rankConstruction
      if onlyType then
        unless prop == (root == control) && !proof do
          throwError "Unexpected rank dependency in the type of {root}"
      else
        unless proof == (root != control && root != realize) do
          throwError "Unexpected rank dependency in the proof of {root}"
      logInfo m!"{root}, type only {onlyType}, reaches rank proposition {prop}, reaches rank proof {proof}"
