import ThreeGlobal.ExchangeLRLive

open ThreePlane.Compute.LR

#print axioms ThreePlane.Compute.LR.Live.solve_eq
#print axioms ThreePlane.Compute.LR.Live.width_le_iff
#print axioms ThreePlane.Compute.LR.Live.measured_eq
#print axioms ThreePlane.Compute.LR.Live.charge_le
#print axioms ThreePlane.Compute.LR.Live.limited_none
#print axioms ThreePlane.Compute.LR.Live.capped_eq
#print axioms ThreePlane.Compute.LR.Live.trial_bounds
#print axioms ThreePlane.Compute.LR.Live.threshold_eq
#print axioms ThreePlane.Compute.LR.Live.choose_eq

private def checkCase (t : List ℕ) : Bool :=
  let d := fastCount t
  let p := Live.prepare (Live.stats []) t
  let b := p.estimate
  Live.solve t == d && p.measured.budget == b && b.widest ≤ d &&
    b.work ≤ (2*t.length+1) * b.widest &&
    [0,1,2,4,8].all fun k =>
      let x := Live.trial k t
      x.widest ≤ k && x.largest ≤ k*k && x.work ≤ (2*t.length+1)*k &&
      Live.threshold k t == (if d ≤ k then some d else none) &&
      Live.capped k t == min k d &&
      Live.limited k t == if b.widest ≤ k then some d else none

private def exhaust (t : List ℕ) : ℕ → Bool
  | 0 => checkCase t
  | n+1 => checkCase t && (List.range 5).all (fun a => exhaust (a :: t) n)

#guard exhaust [] 5

#guard Live.threshold 2 (List.replicate 6 1) == none
#guard Live.limited 2 (List.replicate 6 1) == some 5
#guard Live.threshold 0 [1] == some 0
#guard Live.limited 0 [] == none
#guard Live.limited 16 (List.replicate 4 (10^120)) == none
#guard Live.solve [10^120,10^120,1,1] == 2
#guard Live.charge [10^120,10^120,1,1] == 11
#guard Live.threshold 2 [10^120,10^120,10^120,3*10^120-2] == some 2
#guard Live.capped 5 (List.replicate 1000 1) == 5
#guard Live.choose 1 (fun _ => 777) [1,1,1,1] == 777
#guard Live.choose 11 (fun _ => 777) [1,1,1,1] == 2

run_cmd Lean.logInfo "Matched LR live scan controls"
