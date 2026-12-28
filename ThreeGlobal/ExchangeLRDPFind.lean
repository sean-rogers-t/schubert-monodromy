module

public import ThreeGlobal.ExchangeLRDPOptimal

/-! Descending or ascending central dimension, with a signed sum at equal central dimension. -/

@[expose] public section
namespace ThreePlane.Compute.LR.DP

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

open Product Joint.Fast
namespace Task
variable [Fintype ι] [DecidableEq ι] {d : ℕ} {T : Task ι n} {c : ℤ}
    {e : Fin d ≃ ι} {z : VectorZ ι n}

def find (T : Task ι n) (e : Fin d ≃ ι) (b : Band) : VectorZ ι n :=
  (trial T.high b (fun x => if b.1 ≤ x ∧ x ≤ b.2 then T.select e x else none)).getD 0

theorem find_eq {b : Band} (h : T.Feasible e z)
    (avail : ∀ i, read z i ∈ T.choices (z none) i)
    (bound : b.1 ≤ z none ∧ z none ≤ b.2)
    (primary : ∀ y, T.Feasible e y → b.1 ≤ y none ∧ y none ≤ b.2 →
      sign T.high (y none) ≤ sign T.high (z none))
    (optimal : ∀ y, T.Feasible e y → y none = z none →
      ∀ v, sign T.high (y v) ≤ sign T.high (z v)) :
    T.find e b = z := by
  obtain ⟨y,hy,le⟩ := select_best h avail
  obtain ⟨eq,f⟩ := select_ok hy
  have u := separates eq le (optimal y f eq)
  subst y
  unfold find
  suffices r : trial T.high b (fun x => if b.1 ≤ x ∧ x ≤ b.2 then T.select e x else none) =
      some z by rw [r]; rfl
  apply trial_best bound
  · rwa [ite_eq_left bound]
  intro x y hit
  split at hit
  next hb =>
    obtain ⟨ey,ok⟩ := select_ok hit
    subst x
    exact primary y ok hb
  contradiction
end Task

end ThreePlane.Compute.LR.DP
