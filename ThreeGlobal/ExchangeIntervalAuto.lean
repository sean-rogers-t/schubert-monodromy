module

public import ThreeGlobal.ExchangeIntervalField
public import ThreeGlobal.RealizeLiftCell

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath.Intervals

open Equiv Module

variable {F E Ω : Type} [Field F] [Field E] [Algebra F E] [IsGalois F E]
    {π : (E ≃ₐ[F] E) →* Perm Ω} {x : Ω} {R T : Setoid Ω}
    {M N : IntermediateField F E} {H : Subgroup (E ≃ₐ[F] E)}

variable (op : IsOpen (point π x : Set (E ≃ₐ[F] E)))

include op

theorem agree_point {σ τ : E ≃ₐ[F] E} :
    π σ x = π τ x ↔ ∀ z ∈ fieldOf π x, σ z = τ z := by
  have eq : π σ x = π τ x ↔ τ⁻¹ * σ ∈ point π x := by
    rw [mem_point,map_mul,Perm.coe_mul,Function.comp_apply,map_inv,Perm.inv_def,
      Equiv.symm_apply_eq]
  rw [eq,← fixing op,IntermediateField.mem_fixingSubgroup_iff]
  exact forall_congr' fun _ => forall_congr' fun _ => τ.symm_apply_eq

theorem fixed_iff {σ : E ≃ₐ[F] E} :
    (∀ g, π g x = x → π g (π σ x) = π σ x) ↔
      ∀ z ∈ fieldOf π x, σ z ∈ fieldOf π x := by
  constructor
  · intro fix z hz
    apply (IntermediateField.mem_fixedField_iff _ _).mpr
    intro g hg
    exact (agree_point op (σ := g*σ) (τ := σ)).mp
      (by rw [map_mul]; exact fix g hg) z hz
  · intro all g hg
    rw [← Function.comp_apply (f := π g) (g := π σ),← Perm.coe_mul,← map_mul]
    exact (agree_point op).mpr fun z hz =>
      (IntermediateField.mem_fixedField_iff _ _).mp (all z hz) g hg

theorem automorphisms [IsAlgClosed E] [Finite Ω] (tr : ∀ a b, ∃ g, π g a = b) :
    Nat.card (↥(fieldOf π x) ≃ₐ[F] ↥(fieldOf π x)) =
      Nat.card {y : Ω // ∀ g, π g x = x → π g y = y} := by
  let M := fieldOf π x
  have : Nonempty Ω := ⟨x⟩
  have fin : FiniteDimensional F M :=
    Module.finite_of_finrank_pos ((field_degree tr op).symm ▸ Nat.card_pos)
  choose lift hl using (fun t : M ≃ₐ[F] M => Realize.extend_automorphism M.val t)
  let f : (M ≃ₐ[F] M) → {y : Ω // ∀ g, π g x = x → π g y = y} := fun t =>
    ⟨π (lift t) x,(fixed_iff op).mpr fun z hz => by
      change lift t (M.val ⟨z,hz⟩) ∈ M
      rw [hl]
      exact Subtype.property _⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · intro t u eq
    have e := (agree_point op (σ := lift t) (τ := lift u)).mp (congrArg Subtype.val eq)
    apply AlgEquiv.ext
    intro z
    apply M.val.injective
    exact (hl t z).symm.trans ((e _ z.property).trans (hl u z))
  · rintro ⟨y,hy⟩
    obtain ⟨σ,rfl⟩ := tr x y
    have b := (fixed_iff op).mp hy
    let t : M →ₐ[F] M := (σ.toAlgHom.comp M.val).codRestrict M.toSubalgebra
      fun z => b _ z.property
    have onto : Function.Surjective t :=
      (LinearMap.injective_iff_surjective (f := t.toLinearMap)).mp t.injective
    let u := AlgEquiv.ofBijective t ⟨t.injective,onto⟩
    refine ⟨u,Subtype.ext ((agree_point op (σ := lift u) (τ := σ)).mpr ?_)⟩
    intro z hz
    exact hl u ⟨z,hz⟩

end ThreePlane.Exchange.Wreath.Intervals
