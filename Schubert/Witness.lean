module

public import Schubert.WitnessBlock
public import Schubert.CyclicMarks

@[expose] public section

/-!
# A point with invertible moving-frame differential

At the chosen point the graph, shift and upper tail coordinates all
vanish. The upper marks and lower tails come from the balanced blocks.
We verify invertibility both by reading the components of the linear
term and by evaluating the polynomial used in the divisor argument.
Neither check assumes finiteness of the whole fiber.
-/

noncomputable section
namespace Schubert.Witness
open Matrix FrameMap FrameInputs Augmented MvPolynomial

variable {α β ι K : Type*} [Field K] [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

section

variable (color : ∀ i, Fin (a i) ↪ β) (v : ι → α → K)
    (B : ∀ i, Matrix β (Fin (Fintype.card β - a i)) K)
    (covers : ∀ b : β, ∀ w : α → K, (∀ i, b ∈ Set.range (color i) → w ⬝ᵥ v i = 0) → w = 0)
    (tails : ∀ i, Function.Injective (B i).mulVec)
    (vanish : ∀ i, ∀ b ∈ Set.range (color i), ∀ x, (B i *ᵥ x) b = 0)

/-- An actual source frame at the zero graph. -/
abbrev point : SFrame K α β a := ((0,0), v, 0, B)

include covers tails vanish in
omit [Fintype ι] in
theorem differential_injective :
    Function.Injective (differential (point (a := a) v B)) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨⟨X,l⟩,w,G,D⟩ hz
  have h₁ (i : ι) : X *ᵥ v i + B i *ᵥ l i = 0 := by
    have h := congrFun (congrArg Prod.fst hz) i
    simpa [differential_apply, point, lin, w0] using h
  have h₂ : w = 0 := by
    funext i
    have h := congrFun (congrArg (fun y => y.2.1) hz) i
    simpa [differential_apply, point, lin, dw0] using h
  have h₃ : G = 0 := congrArg (fun y => y.2.2.1) hz
  have h₄ : D = 0 := by
    funext i
    have h := congrFun (congrArg (fun y => y.2.2.2) hz) i
    simpa [differential_apply, point, lin] using h
  exact Prod.ext (kernel_zero color v B covers tails vanish (X,l) h₁)
    (Prod.ext h₂ (Prod.ext h₃ h₄))

include covers tails vanish in
theorem eval_ne [DecidableEq β] [DecidableEq ι] (k : Type*) [Field k] [Algebra k K]
    (e : (ι × β) ≃ Out α β ι a) :
    aeval (entries (point (a := a) v B)) (jacobian k (Extra α β a) e) ≠ 0 := by
  let z := point (a := a) v B
  have eq : B = fun i => Matrix.of fun r h => equations z i (Pi.single r 1) h := by
    funext i
    ext r h
    exact coeffs z i r h
  have mat : raw e v B = matrix e v (equations z) :=
    (congrArg (raw e v) eq).trans (raw_field e v _)
  rw [as_coords, aeval_jacobian]
  change (matrix e v (equations z)).det ≠ 0
  rw [← mat, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  exact raw_injective color v B covers tails vanish e

end

/-- Positive dimensions and the dimension sum suffice for the witness.
In particular blocks of full width, and even zero-width blocks, are allowed. -/
theorem exists_transverse (K α β : Type*) [Field K] [Infinite K] [Fintype α] [Fintype β]
    {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β) :
    ∃ z : SFrame K α β a, (∀ i, z.2.1 i ≠ 0) ∧
      (∀ i, Function.Injective (z.2.2.2 i).mulVec) ∧
      (∀ i, Function.Injective (frame (forget z) i)) ∧ Function.Bijective (differential z) := by
  obtain ⟨color,v,hv,covers⟩ := Cyclic.exists_marks K α β a hk hm cap total
  choose B tails vanish using fun i => exists_tail K (color i)
  obtain ⟨e⟩ := exists_equiv a cap total
  let z := point (a := a) v B
  have dim := (sourceChange e z).finrank_eq.trans (targetChange z).finrank_eq.symm
  have hi := differential_injective color v B covers tails vanish
  exact ⟨z,hv,tails,Intrinsic.frame_inj z hv tails,hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp hi⟩

/-- The universal augmented determinant is a nonzero polynomial. -/
theorem jacobian_ne_zero (k : Type*) [Field k] [Infinite k] [DecidableEq β] [DecidableEq ι]
    (e : (ι × β) ≃ Out α β ι a)
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β) :
    jacobian k (Extra α β a) e ≠ 0 := by
  obtain ⟨color,v,_,covers⟩ := Cyclic.exists_marks k α β a hk hm cap total
  choose B tails vanish using fun i => exists_tail k (color i)
  intro h
  exact eval_ne color v B covers tails vanish k e (h ▸ map_zero _)

end Schubert.Witness
