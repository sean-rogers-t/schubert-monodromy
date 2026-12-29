module

public import ThreeGlobal.ExchangeComplexitySeparationLog

/-!
# Observe the first meeting in the rank solver

Carry the test log through the first reduction and keep
the ordinary recursion unchanged thereafter. The output projection
equals the packed solver, including its early certificate branch.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Separation

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality Wreath

variable {ι : Type} {n k m d : ℕ} {p : ι → Fin k → ℕ}
    [Fintype ι] [DecidableEq ι] (kernel : Packed.Kernel)

def reduction (e : Fin d ≃ ι) (r : VectorZ ι n) (D : ℕ) :
    Log × (VectorZ ι n × ℕ × ℕ) :=
  let h := Fast.memo e r
  let visit := recorded kernel e h.get
  let a := Fast.memo e (visit.2.getD 0)
  let c := Fast.memo e (dims ι n - (h.get+h.get-a.get))
  let α := Packed.low kernel e h.get c.get
  let w := Fast.memo e (a.get+α.get)
  let R := Packed.high kernel e h.get w.get
  let y := R.get - h.get
  let l := Fast.memo e (α.get+y)
  let b := Fast.memo e (α.get-a.get-y)
  (visit.1,Packed.jump kernel e l.get b.get D)

theorem reduction_snd (e : Fin d ≃ ι) (r : VectorZ ι n) (D : ℕ) :
    (reduction kernel e r D).2 = Packed.reduce kernel e r D := by
  simp only [reduction,recorded_snd,Packed.reduce,Packed.base]

def run (e : Fin d ≃ ι) : ℕ → VectorZ ι n → ℕ → Log × List (ℕ × ℕ)
  | 0, _, _ => ([],[])
  | fuel+1, r, D =>
    if D ≤ 1 then ([],[]) else
    if fuel = 0 then ([],[(D,1)]) else
      let visit := reduction kernel e (Saturate.close (Fast.memo e r).get) D
      let a := visit.2
      let N := a.2.1
      let j := a.2.2
      (visit.1, restore N j (Packed.run kernel e fuel a.1 (D*j / (N-j+1))))

theorem run_snd (e : Fin d ≃ ι) (fuel : ℕ) (r : VectorZ ι n) (D : ℕ) :
    (run kernel e fuel r D).2 = Packed.run kernel e fuel r D := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rw [run,Packed.run]
    split_ifs <;> simp only [reduction_snd]

def outcome (s : Shape p n m) (e : Fin d ≃ ι) (D : ℕ) : Log × Answer :=
  if D ≤ 65536 ∧ Certificate.early k m (Fintype.card ι) D = true then ([],Pieri.single D)
  else if D = 0 then ([],answer none) else
    let visit := run kernel e (depth k m (Fintype.card ι)) (ranks (heights s) k) D
    (visit.1,answer (some visit.2))

theorem outcome_snd (s : Shape p n m) (e : Fin d ≃ ι) (D : ℕ) :
    (outcome kernel s e D).2 = Packed.outcome kernel s e D := by
  rw [outcome,Packed.outcome]
  split_ifs <;> simp only [run_snd]

def observe (s : Shape p n m) (e : Fin d ≃ ι) :=
  outcome kernel s e (kernel.degree (Product.ofShape s e))

theorem observe_snd (s : Shape p n m) (e : Fin d ≃ ι) :
    (observe kernel s e).2 = Packed.solve kernel s e :=
  outcome_snd kernel s e _

theorem outcome_fst (s : Shape p n m) (e : Fin d ≃ ι) (D : ℕ) (many : 1 < D)
    (enough : 2 ≤ depth k m (Fintype.card ι))
    (active : ¬ (D ≤ 65536 ∧ Certificate.early k m (Fintype.card ι) D = true)) :
    (outcome kernel s e D).1 = (recorded kernel e (initial e (ranks (heights s) k))).1 := by
  rw [outcome,ite_eq_right active,ite_eq_right (by omega : D ≠ 0)]
  obtain ⟨t,eq⟩ := Nat.exists_eq_add_of_le enough
  rw [eq,Nat.add_comm 2 t,run,ite_eq_right (by omega : ¬ D ≤ 1),
    ite_eq_right (by omega : t+1 ≠ 0)]
  rfl

open Entrance (raw)

theorem observe_log {B : ℕ} (s : Shape (rows k (raw k m B)) (k+m) m)
    (hk : 4 ≤ k) (room : k + 2*B ≤ m) (labels : 3 < (raw k m B).length)
    (big : 65536 < kernel.degree (Product.ofShape s (Equiv.refl _))) :
    (observe kernel s (Equiv.refl _)).1 =
      (recorded kernel (Equiv.refl _) (initial (Equiv.refl _) (ranks (heights s) k))).1 := by
  have enough : 2 ≤ depth k m (Fintype.card (Fin (raw k m B).length)) := by
    rw [Fintype.card_fin,depth,ite_eq_right (by omega)]
    omega
  exact outcome_fst kernel s (Equiv.refl _) _ (by omega) enough (fun h => (not_le_of_gt big) h.1)

theorem observe_fst {B : ℕ} (s : Shape (rows k (raw k m B)) (k+m) m)
    (hk : 4 ≤ k) (room : k + 2*B ≤ m) (labels : 3 < (raw k m B).length)
    (big : 65536 < kernel.degree (Product.ofShape s (Equiv.refl _))) :
    (observe kernel s (Equiv.refl _)).1.map Prod.fst = (List.range (k-2+1)).reverse.map Nat.cast := by
  rw [observe_log kernel s hk room labels big,
    recorded_eq,raw_search kernel s (by omega) room]
  simp only [List.map_map,Function.comp_def]

end ThreePlane.Compute.LR.Separation
