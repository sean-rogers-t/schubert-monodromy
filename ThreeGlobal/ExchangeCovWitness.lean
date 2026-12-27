module

public import ThreeGlobal.ExchangeCovAction

/-!
# The rank incidence is stable on both sides

Transform the witness by the inverse on its domain or the forward
matrix on its range. At every vertex both rank inequalities follow
by composing with a matrix and its inverse.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Branch.FrameLaw

open Matrix MvPolynomial ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Obstruction Block CutField

variable {K L E R S ι J T : Type} [Field K] [Field L] [Field E] [Algebra K E] [Algebra K L]
    [CommRing R] [CommRing S] {n : ℕ} {h z : ArmVertex ι n → ℕ}

variable {H : Family h E} {Z : Family z E} {F : VertexMaps h z E}
  {b : VectorZ ι n} {p : MvPolynomial (Block.Index h ⊕ Block.Index z) K}

theorem backward {U V : VertexMaps h h E} (vu : V*U = 1) :
    Intertwines (move U V H) H V ∧
    Intertwines H (move U V H) U := by
  constructor
  · intro a
    rw [move,← Matrix.mul_assoc,← Matrix.mul_assoc,
      show V (armTarget a) * U (armTarget a) = 1 from congrFun vu _,Matrix.one_mul]
  intro a
  rw [move,Matrix.mul_assoc _ (V _),
    show V (armSource a) * U (armSource a) = 1 from congrFun vu _,Matrix.mul_one]

theorem transformed_source (hf : Intertwines H Z F) (rf : ∀ v, ((F v).rank : ℤ) = b v)
    {U V : VertexMaps h h E} (vu : V*U = 1) :
    Intertwines (move U V H) Z (fun v => F v * V v) ∧
    ∀ v, ((F v * V v).rank : ℤ) = b v := by
  refine ⟨hf.comp (backward vu).1,fun v => ?_⟩
  rw [← rf,Int.ofNat_inj]
  refine le_antisymm (rank_mul_le_left _ _) ?_
  have a := rank_mul_le_left (F v * V v) (U v)
  rwa [Matrix.mul_assoc,show V v * U v = 1 from congrFun vu v,Matrix.mul_one] at a

theorem transformed_target (hf : Intertwines H Z F) (rf : ∀ v, ((F v).rank : ℤ) = b v)
    {U V : VertexMaps z z E} (vu : V*U = 1) :
    Intertwines H (move U V Z) (fun v => U v * F v) ∧
    ∀ v, ((U v * F v).rank : ℤ) = b v := by
  refine ⟨(backward vu).2.comp hf,fun v => ?_⟩
  rw [← rf,Int.ofNat_inj]
  refine le_antisymm (rank_mul_le_right _ _) ?_
  have a := rank_mul_le_right (V v) (U v * F v)
  rwa [← Matrix.mul_assoc,show V v * U v = 1 from congrFun vu v,Matrix.one_mul] at a

omit [Field E] in
theorem flip_tuple (H : Family h E) (Z : Family z E) :
    tuple (Equiv.sumComm _ _) Z (values H) = Sum.elim (values H) (values Z) := by
  funext j
  cases j <;> rfl

theorem stable_both (d : RankDivisor K H Z b)
    (eq : entryIdeal K (Sum.elim (values H) (values Z)) = Ideal.span {p})
    (np : p ≠ 0) (mem : p ∈ incidenceIdeal K h z b) :
    Stable (h := h) (e := Equiv.refl _) p ∧ Stable (h := z) (e := Equiv.sumComm _ _) p := by
  obtain ⟨F,_,hf,rf,_⟩ := d.line
  constructor
  · refine stable_of_point (M := H) (y := values Z) np eq ?_
    intro U V vu _
    obtain ⟨a,r⟩ := transformed_source hf rf vu
    exact Incidence.le_pair K a r mem
  refine stable_of_point (M := Z) (y := values H) np (by rw [flip_tuple,eq]) ?_
  intro U V vu _
  obtain ⟨a,r⟩ := transformed_target hf rf vu
  rw [flip_tuple]
  exact Incidence.le_pair K a r mem

end ThreePlane.Exchange.Branch.FrameLaw
