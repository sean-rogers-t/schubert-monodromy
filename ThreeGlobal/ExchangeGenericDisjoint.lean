module

public import ThreeGlobal.ExchangeGenericSplitting

/-!
# Independent actions on the splitting field and the extended constants

Within a single algebraic closure, arbitrary restrictions to the two
fields can be realized by one automorphism. In particular, the two
fields intersect in the flag field itself.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Place

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Profile ThreePlane.Cover

variable {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ} (s : Shape a n m)

include s in
/-- Splice two absolute automorphisms over the flag field. -/
theorem arithmetic_independent (σ τ : Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n) :
    let F := CellField K ι n
    let E := Generic K ι n
    ∃ ρ : E ≃ₐ[F] E,
      (∀ z ∈ IntermediateField.fixedField (geometricAction K n m a).ker, ρ z = σ z) ∧
      (∀ z ∈ IntermediateField.adjoin F {z : E | IsAlgebraic K z}, ρ z = τ z) := by
  let F := CellField K ι n
  let E := Generic K ι n
  obtain ⟨u,fixed,eq,_⟩ := arithmetic_fixed_constants s (τ⁻¹ * σ)
  have hm : σ⁻¹ * (τ * u) ∈ (geometricAction K n m a).ker := by
    rw [MonoidHom.mem_ker,map_mul,map_mul,eq,map_mul,map_inv,map_inv,
      mul_inv_cancel_left,inv_mul_cancel]
  refine ⟨τ * u,fun z hz => ?_,fun z hz => congrArg τ ?_⟩
  · exact σ.symm_apply_eq.mp ((IntermediateField.mem_fixedField_iff _ _).mp hz _ hm)
  exact IntermediateField.adjoin_induction F (motive := fun y _ => u y = y)
    (fun w hw => fixed w hw) (fun w => u.commutes w)
    (fun _ _ _ _ h₁ h₂ => by rw [map_add,h₁,h₂])
    (fun _ _ hw => by rw [map_inv₀,hw])
    (fun _ _ _ _ h₁ h₂ => by rw [map_mul,h₁,h₂]) hz

include s in
theorem arithmetic_intersection :
    let F := CellField K ι n
    let E := Generic K ι n
    IntermediateField.fixedField (geometricAction K n m a).ker ⊓
      IntermediateField.adjoin F {z : E | IsAlgebraic K z} = ⊥ := by
  apply bot_unique
  intro z hz
  apply (InfiniteGalois.mem_bot_iff_fixed (k := CellField K ι n) z).mpr
  intro σ
  obtain ⟨_,left,right⟩ := arithmetic_independent s σ 1
  exact (left z hz.1).symm.trans (right z hz.2)

end ThreePlane.Place
