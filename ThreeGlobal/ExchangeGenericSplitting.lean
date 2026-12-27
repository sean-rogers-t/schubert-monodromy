module

public import ThreeGlobal.ExchangeGenericRegular

/-!
# The finite Galois splitting field

The common pointwise kernel is open by using bases for all solution
planes. Its fixed field has degree given by the order of the recovered
tower. The absolute Galois group acts here on the generic points.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Place

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Profile ThreePlane.Cover
open ThreePlane.Exchange ThreePlane.Exchange.Wreath ThreePlane.Duality Module

variable {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ} (s : Shape a n m)

section

variable {F E Ω : Type} [Field F] [Field E] [Algebra F E] [IsGalois F E]

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

private theorem stable (P : Submodule E (Fin n → E)) :
    ∀ᶠ σ : E ≃ₐ[F] E in nhds 1, conjugatePlane σ P = P := by
  let b := Module.finBasis E P
  let v (i : Fin (finrank E P)) := (b i).val
  have hs : Submodule.span E (Set.range v) = P := by
    have eq := congrArg (Submodule.map P.subtype) b.span_eq
    rw [Submodule.map_span,← Set.range_comp,Submodule.map_subtype_top] at eq
    exact eq
  have fixes : ∀ᶠ σ : E ≃ₐ[F] E in nhds 1, ∀ i j, σ (v i j) = v i j := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    exact (stabilizer_isOpen_of_isIntegral (K := F) (v i j)).mem_nhds (Subgroup.one_mem _)
  filter_upwards [fixes] with σ hσ
  have eq : (conjugateVec σ).toLinearMap ∘ v = v := funext fun i => funext (hσ i)
  rw [← hs,conjugatePlane,Submodule.map_span,← Set.range_comp,eq]

private theorem splitting [Finite Ω] (π : (E ≃ₐ[F] E) →* Equiv.Perm Ω)
    (V : Ω → Submodule E (Fin n → E)) (inj : Function.Injective V)
    (move : ∀ σ P, V (π σ P) = conjugatePlane σ (V P)) :
    let A := ↥(IntermediateField.fixedField π.ker)
    FiniteDimensional F A ∧ IsGalois F A ∧ finrank F A = imageOrder π ∧
      ∃ e : (A ≃ₐ[F] A) ≃* π.range, ∀ (σ : E ≃ₐ[F] E) (x : A),
        (e.symm (π.rangeRestrict σ) x).val = σ x.val := by
  have op : IsOpen (π.ker : Set (E ≃ₐ[F] E)) := by
    refine π.ker.isOpen_of_mem_nhds (g := 1) ?_
    have aux : ∀ᶠ σ : E ≃ₐ[F] E in nhds 1, ∀ P, conjugatePlane σ (V P) = V P :=
      Filter.eventually_all.mpr fun P => stable _
    filter_upwards [aux] with σ hs
    exact MonoidHom.mem_ker.mpr (Equiv.Perm.ext fun P => inj ((move σ P).trans (hs P)))
  let H : ClosedSubgroup (E ≃ₐ[F] E) := ⟨π.ker,π.ker.isClosed_of_isOpen op⟩
  let A := IntermediateField.fixedField π.ker
  have eq : A.fixingSubgroup = π.ker := InfiniteGalois.fixingSubgroup_fixedField H
  have both := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois A).mp
    (by rw [eq]; exact ⟨op,π.normal_ker⟩)
  have : H.toSubgroup.Normal := π.normal_ker
  let e : (A ≃ₐ[F] A) ≃* π.range := (InfiniteGalois.normalAutEquivQuotient H).symm.trans
    (QuotientGroup.quotientKerEquivRange π)
  have := both.1
  have := both.2
  refine ⟨both.1,both.2,(IsGalois.card_aut_eq_finrank F A).symm.trans
    (Nat.card_congr e.toEquiv),e,fun σ x => ?_⟩
  have he : e.symm (π.rangeRestrict σ) = σ.restrictNormal A := by
    let q := QuotientGroup.quotientKerEquivRange π
    change InfiniteGalois.normalAutEquivQuotient H (q.symm (q (QuotientGroup.mk σ))) = _
    rw [q.symm_apply_apply]
    rfl
  rw [he]
  exact σ.restrictNormal_commutes A x

end

include s in
/-- Both point sets have this splitting field by `arithmetic_kernel`. -/
theorem arithmetic_splitting :
    let F := CellField K ι n
    let π := geometricAction K n m a
    let A := ↥(IntermediateField.fixedField π.ker)
    FiniteDimensional F A ∧ IsGalois F A ∧ finrank F A = imageOrder π ∧
      ∃ e : (A ≃ₐ[F] A) ≃* π.range, ∀ (σ : Generic K ι n ≃ₐ[F] Generic K ι n) (x : A),
        (e.symm (π.rangeRestrict σ) x).val = σ x.val := by
  have := (geometric_cell_finite K s).1
  exact splitting (geometricAction K n m a) Subtype.val Subtype.val_injective
    (fun _ _ => rfl)

end ThreePlane.Place
