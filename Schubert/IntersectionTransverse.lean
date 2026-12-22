module

public import Schubert.IntersectionScheme

@[expose] public section

/-!
# The determinantal intersection at a transverse tuple
-/

noncomputable section
namespace Schubert.Intersection
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open Global Relative

universe u

variable {k K α β ι : Type u} [Field k] [Field K]
    [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (B : Inputs K α β (Model.inputRanks α β a))

variable (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)

variable [IsAlgClosed K]
    (tr : ∀ H : Solutions (Fintype.card α) (underlying B),
      (∀ i, Module.finrank K (H.val ⊓ (B i).toSubmodule : Submodule K _) = 1) ∧
        Intrinsic.Regular H.val (underlying B))

include hk cap total tr in
theorem etale : IsFinite (toField B) ∧ Etale (toField B) ∧
    input K (a:=a) B (closedPoint K) ∈ finiteOpen K α β a := by
  let f := projection K α β a
  let v := input K (a:=a) B
  have := projection_proper K α β a
  obtain ⟨V,hv,hE,hF⟩ := Divisorial.transverse_neighborhood K hk cap total B tr
  have lt : Set.range v ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    rw [Subsingleton.elim x (closedPoint K)]
    exact hv
  let q := IsOpenImmersion.lift V.ι v lt
  have eq : q ≫ V.ι = v := IsOpenImmersion.lift_fac _ _ _
  have pb : IsPullback (pullback.fst f v) (pullback.snd f v) f (q ≫ V.ι) := by
    rw [eq]; exact IsPullback.of_hasPullback _ _
  have sq := IsPullback.of_right' pb (isPullback_morphismRestrict f V).flip
  have fin : IsFinite (f ∣_ V) := (ProperOpen.restrict_isFinite_iff f V).mpr
    (by rw [show ProperOpen.finiteOpen f = _ from finite_open_eq K α β a]; exact hF)
  exact ⟨MorphismProperty.of_isPullback sq fin,MorphismProperty.of_isPullback sq hE,hF hv⟩

include hk cap total tr in
def sections :
    {s : Spec ↧K ⟶ fiber B // s ≫ toField B = 𝟙 _} ≃
    Solutions (Fintype.card α) (underlying B) := by
  have h := (etale B hk cap total tr).2.2
  have mem : test B (closedPoint K) ∈ (problem α β a).finiteLocus := by
    change (input K (a:=a) B ≫ down K α β a) (closedPoint K) ∈ (problem α β a).finiteLocus at h
    rw [input_down] at h
    exact h
  let D := problem α β a
  let g := D.unmarked (Nat.add_pos_left hk _) (test B) mem
  have e : D.target ↧K (test B) = B := Equiv.apply_symm_apply _ _
  let i : fiber B ≅ pullback D.proj (test B) := (absolute B).isoPullback
  let r : {s : Spec ↧K ⟶ fiber B // s ≫ toField B = 𝟙 _} ≃
      {s : Spec ↧K ⟶ pullback D.proj (test B) // s ≫ pullback.snd _ _ = 𝟙 _} :=
    { toFun := fun s => ⟨s.val ≫ i.hom, by
        rw [Category.assoc,(absolute B).isoPullback_hom_snd]; exact s.property⟩
      invFun := fun s => ⟨s.val ≫ i.inv, by
        rw [Category.assoc,← (absolute B).isoPullback_hom_snd,i.inv_hom_id_assoc]; exact s.property⟩
      left_inv := fun s => Subtype.ext (by simp)
      right_inv := fun s => Subtype.ext (by simp) }
  exact r.trans ((ProperOpen.liftSectionEquiv D.proj (test B)).symm.trans
    (g.trans (Equiv.cast (congrArg (fun u => Solutions (Fintype.card α) (underlying u)) e))))

end Schubert.Intersection
