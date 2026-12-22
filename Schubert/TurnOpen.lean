module
public import Schubert.TurnSchemes
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

@[expose] public section

/-! # Transport of finite and étale neighborhoods -/

noncomputable section
namespace Schubert.Reindex
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Global Relative

universe u

section Morphisms
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (r : X ⟶ X) (s : Y ⟶ Y)
  [IsIso r] [IsIso s] (sq : r ≫ f = f ≫ s)

include sq in
theorem etale_back {T : Scheme.{u}} (x : T ⟶ X)
    (h : ∃ U : X.Opens, Set.range (x ≫ r) ⊆ U ∧ Etale (U.ι ≫ f)) :
    ∃ V : X.Opens, Set.range x ⊆ V ∧ Etale (V.ι ≫ f) := by
  obtain ⟨U,hr,et⟩ := h
  let V := r ⁻¹ᵁ U
  refine ⟨V, ?_, ?_⟩
  · rintro _ ⟨p,rfl⟩
    exact hr ⟨p,rfl⟩
  · have : Etale ((V.ι ≫ f) ≫ s) := by
      rw [Category.assoc,← sq,← Category.assoc,show V = r ⁻¹ᵁ U from rfl,
        ← morphismRestrict_ι,Category.assoc]
      infer_instance
    exact Etale.of_comp _ s

omit [IsIso s] in
include sq in
theorem finite_back [IsProper f] (y : Y)
    (h : s y ∈ ProperOpen.finiteOpen f) : y ∈ ProperOpen.finiteOpen f := by
  apply (ProperOpen.mem_finiteOpen f _).mpr
  have fin := (ProperOpen.mem_finiteOpen f _).mp h
  apply Set.Finite.of_finite_image (f := r) _ r.isOpenEmbedding.injective.injOn
  apply fin.subset
  rintro _ ⟨x,hx,rfl⟩
  change f x = y at hx
  change (r ≫ f) x = s y
  rw [sq,Scheme.Hom.comp_apply,hx]

end Morphisms

variable {α β ι : Type u} [Fintype α] [Fintype β] [Fintype ι]
  (p : Equiv.Perm (α ⊕ β)) (k : Type u) [Field k] {a : ι → ℕ}
  {K : Type u} [Field K] [Algebra k K]

theorem etale_turn_back (T : Total K α β (Model.inputRanks α β a))
    (h : ∃ U : (Relative.Marked k α β a).Opens,
      Set.range (marked k (a:=a) (turnTotal p T)) ⊆ U ∧ Etale (U.ι ≫ projection k α β a)) :
    ∃ U : (Relative.Marked k α β a).Opens,
      Set.range (marked k (a:=a) T) ⊆ U ∧ Etale (U.ι ≫ projection k α β a) := by
  apply etale_back _ _ _ (turn_projection p k a) (marked k (a:=a) T)
  rwa [turn_marked]

theorem etale_turn_iff (T : Total K α β (Model.inputRanks α β a)) :
    (∃ U : (Relative.Marked k α β a).Opens,
      Set.range (marked k (a:=a) (turnTotal p T)) ⊆ U ∧ Etale (U.ι ≫ projection k α β a)) ↔
    ∃ U : (Relative.Marked k α β a).Opens,
      Set.range (marked k (a:=a) T) ⊆ U ∧ Etale (U.ι ≫ projection k α β a) := by
  refine ⟨etale_turn_back p k T, fun h => etale_turn_back p.symm k _ ?_⟩
  rwa [turnTotal_inverse]

theorem finite_turn_back (B : Inputs K α β (Model.inputRanks α β a))
    (h : input k (a:=a) (turnInputs p B) (IsLocalRing.closedPoint K) ∈ finiteOpen k α β a) :
    input k (a:=a) B (IsLocalRing.closedPoint K) ∈ finiteOpen k α β a := by
  let := projection_proper k α β a
  rw [← finite_open_eq]
  apply finite_back _ _ _ (turn_projection p k a)
  change (input k (a:=a) B ≫ turnBase p k a) _ ∈ _
  rwa [turn_input,finite_open_eq]

theorem finite_turn_iff (B : Inputs K α β (Model.inputRanks α β a)) :
    input k (a:=a) (turnInputs p B) (IsLocalRing.closedPoint K) ∈ finiteOpen k α β a ↔
    input k (a:=a) B (IsLocalRing.closedPoint K) ∈ finiteOpen k α β a := by
  refine ⟨finite_turn_back p k B, fun h => finite_turn_back p.symm k _ ?_⟩
  rwa [turnInputs_inverse]

end Schubert.Reindex
