module

public import ThreeGlobal.ExchangeLRDPData
public import ThreeGlobal.ExchangeLRJointFast

/-! A single additive constraint in two Grassmannian products, with either direction of optimization. -/

@[expose] public section
namespace ThreePlane.Compute.LR.DP

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

open Product
variable {d : ℕ}

def labels (e : Fin d ≃ ι) := List.ofFn e

theorem mem_labels (e : Fin d ≃ ι) (i : ι) : i ∈ labels e :=
  List.mem_ofFn.mpr (e.surjective i)

theorem nodup_labels (e : Fin d ≃ ι) : (labels e).Nodup :=
  List.nodup_ofFn.mpr e.injective

theorem sum_labels [Fintype ι] (e : Fin d ≃ ι) (g : ι → ℤ) :
    ((labels e).map g).sum = ∑ i, g i := by
  rw [labels,List.map_ofFn,Fin.sum_ofFn]
  exact Equiv.sum_comp e g

theorem Spec.product_iff [Fintype ι] (e : Fin d ≃ ι) (P : Spec ι n)
    (c : ℤ) (f : ι → Arm n) :
    Inside.fitsWith e P.ambient (applyAt P.rule (paste c f)) = true ↔
      P.center c ∧ (∀ i, P.valid c i (f i)) ∧
        ∃ x, 0 < product ((labels e).map fun i => P.shape c i (f i)) x := by
  rw [Inside.fitsWith]
  split
  next h =>
    have ht := (P.valid_iff c f).mp h
    rw [Positive.test_spec,and_iff_right ht.1,and_iff_right ht.2]
    have eq : Positive.parts h.fits e =
        (labels e).map fun i => P.shape c i (f i) := by
      rw [Positive.parts,labels,List.map_ofFn]
      congr 1
      funext i
      exact get_injective (P.shape_eq c (e i) f h).symm
    rw [eq]
    exact exists_congr fun z => Iff.of_eq (congrArg (fun x : ℕ => 0 < x)
      (coefficient_correct ((labels e).map fun i => P.shape c i (f i)) z))
  next hn =>
    exact iff_of_false Bool.false_ne_true (fun p =>
      hn ((P.valid_iff c f).mpr ⟨p.1,p.2.1⟩))

structure Task (ι : Type) (n : ℕ) where
  first : Spec ι n
  second : Spec ι n
  source : Rule ι n
  target : Rule ι n
  choices : ℤ → ι → List (Arm n)
  high : Bool

namespace Task
variable (T : Task ι n) (c : ℤ) (i : ι) (a : Arm n)
abbrev Slot := Ticket n (T.first.height c) (T.first.width c) (T.second.height c) (T.second.width c)

def total := -(T.source none c * T.target none c)
def score := armForm (read (column T.source c a) i)
  (read (column T.target c a) i) (T.target none c)

def profit (high : Bool) (a : Arm n) :=
  ∑ j, Joint.Fast.sign high (a j)

def ticket : T.Slot c :=
  ⟨a,T.first.shape c i a,T.second.shape c i a,T.score c i a,profit T.high a⟩

def offered := ((T.choices c i).filter fun u => T.first.valid c i u ∧
    T.second.valid c i u).map (T.ticket c i)

def Feasible [Fintype ι] (e : Fin d ≃ ι) (z : VectorZ ι n) :=
  euler (applyAt T.source z) (applyAt T.target z) = 0 ∧
    Inside.fitsWith e T.first.ambient (applyAt T.first.rule z) = true ∧
    Inside.fitsWith e T.second.ambient (applyAt T.second.rule z) = true

theorem zero_iff [Fintype ι] (e : Fin d ≃ ι) (f : ι → Arm n) :
    euler (applyAt T.source (paste c f)) (applyAt T.target (paste c f)) = 0 ↔
      ((labels e).map fun j => T.score c j (f j)).sum = T.total c := by
  rw [euler_arms,sum_labels,add_comm,← eq_neg_iff_add_eq_zero]
  rfl

end Task

end ThreePlane.Compute.LR.DP
