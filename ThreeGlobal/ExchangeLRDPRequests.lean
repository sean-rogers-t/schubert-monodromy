module

public import ThreeGlobal.ExchangeLRDPFind
public import ThreeGlobal.ExchangeLRChoices
public import ThreeGlobal.ExchangeLRPure

/-! The three optimizations as simultaneous LR products. A vacuous factor occupies the zero rectangle. -/

@[expose] public section
namespace ThreePlane.Compute.LR.DP

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

open Product Joint.Fast
variable {d : ℕ}

theorem zero_product (l : List (Part 0 0)) : 0 < product l (emptyPart 0 0) := by
  induction l with
  | nil => simp [product_nil,size_emptyPart]
  | cons a l ih =>
    have ea : a = emptyPart 0 0 := get_injective (funext fun i => Fin.elim0 i)
    rw [ea,extend_support]
    refine ⟨_,ih,?_⟩
    rw [mem_transition,binary_row _ _ _ (fun _ _ => rfl)]
    decide

theorem trivial_fits [Fintype ι] (e : Fin d ≃ ι) :
    Inside.fitsWith e (0 : VectorZ ι n) 0 = true := by
  have h : Inside.Valid (0 : VectorZ ι n) 0 := ⟨fun _ => ⟨le_rfl,le_rfl⟩,fun _ => le_rfl⟩
  rw [Inside.fitsWith,dite_eq_left h, Positive.test_spec]
  exact ⟨emptyPart 0 0,(zero_product (Positive.parts h.fits e)).trans_eq
    (coefficient_correct (Positive.parts h.fits e) (emptyPart 0 0)).symm⟩

def blank (ι : Type) (n : ℕ) : Spec ι n := ⟨0,fun _ _ => 0⟩

def meetings (r : VectorZ ι n) : Task ι n where
  first := ⟨r,fun _ x => x⟩
  second := ⟨dims ι n-r,fun i x => r i-x⟩
  source := fun _ x => x
  target := fun i x => dims ι n i-(r i+r i-x)
  choices := Choices.meet r
  high := true

def downward (r c : VectorZ ι n) : Task ι n where
  first := ⟨r,fun _ x => x⟩
  second := blank ι n
  source := fun _ x => x
  target := fun i _ => c i
  choices := Choices.lower r c
  high := true

def upward (r w : VectorZ ι n) : Task ι n where
  first := ⟨dims ι n-r,fun i x => x-r i⟩
  second := blank ι n
  source := fun i _ => w i
  target := fun i x => dims ι n i - x
  choices := Choices.upper r w
  high := false

variable [Fintype ι] [Encodable ι] [DecidableEq ι]
structure Ordinary (r : VectorZ ι n) : Prop where
  copy : ∃ u : ι → Arrows n ℂ, Problem ℚ u r ∧ Nonempty (Fiber u r)
  left : Inside.Increasing r
  right : Inside.Increasing (dims ι n - r)

theorem Ordinary.meet (o : Ordinary r) (e : Fin d ≃ ι) (z : VectorZ ι n) :
    (meetings r).Feasible e z ↔ Joint.pair r r z = true := by
  obtain ⟨u,h,⟨P⟩⟩ := o.copy
  change euler z (dims ι n - (r+r-z)) = 0 ∧ Inside.fitsWith e r z = true ∧
    Inside.fitsWith e (dims ι n-r) (r-z) = true ↔ _
  rw [Profiles.criterion h P,Profiles.below h P,Profiles.above h P,
    Inside.belowWith h P o.left, Inside.aboveWith h P o.right,← add_sub_assoc]

theorem Ordinary.down (o : Ordinary r) (e : Fin d ≃ ι) (c z : VectorZ ι n) :
    (downward r c).Feasible e z ↔ euler z c = 0 ∧ Joint.nested z r = true := by
  obtain ⟨u,h,⟨P⟩⟩ := o.copy
  change euler z c = 0 ∧ Inside.fitsWith e r z = true ∧
    Inside.fitsWith e (0 : VectorZ ι n) 0 = true ↔ _
  rw [Profiles.below h P, Inside.belowWith h P o.left, trivial_fits,and_iff_left rfl]

theorem Ordinary.up (o : Ordinary r) (e : Fin d ≃ ι) (w z : VectorZ ι n) :
    (upward r w).Feasible e z ↔
      euler w (dims ι n-z) = 0 ∧ Joint.nested r z = true := by
  obtain ⟨u,h,⟨P⟩⟩ := o.copy
  change euler w (dims ι n-z) = 0 ∧ Inside.fitsWith e (dims ι n-r) (z-r) = true ∧
    Inside.fitsWith e (0 : VectorZ ι n) 0 = true ↔ _
  rw [Profiles.above h P, Inside.aboveWith h P o.right, add_sub_cancel,trivial_fits,and_iff_left rfl]

end ThreePlane.Compute.LR.DP
