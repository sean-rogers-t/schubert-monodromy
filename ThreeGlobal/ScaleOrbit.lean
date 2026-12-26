module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# A nonzero multiplicative witness in the base

Only the orbit of one element is multiplied. The ambient Galois group
need not be finite. No extension of a valuation has to be selected.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Place.Scale

variable (A F : Type) {E : Type} [CommRing A] [IsIntegrallyClosed A]
    [Field F] [Field E] [Algebra A F] [IsFractionRing A F] [Algebra A E]
    [Algebra F E] [IsScalarTower A F E] [IsGalois F E]

/-- A multiplicatively closed predicate on all conjugates of a nonzero
integral element holds on some nonzero element of the normal base. -/
theorem orbit_witness (P : E → Prop) (mul : ∀ x y, P x → P y → P (x * y))
    (y : E) (hy : IsIntegral A y) (ne : y ≠ 0)
    (all : ∀ σ : E ≃ₐ[F] E, P (σ y)) : ∃ c : A, c ≠ 0 ∧ P (algebraMap A E c) := by
  classical
  have fin : (Set.range fun σ : E ≃ₐ[F] E => σ y).Finite := by
    apply ((minpoly F y).rootSet_finite E).subset
    rintro _ ⟨σ, rfl⟩
    rw [Polynomial.mem_rootSet, ← minpoly.algEquiv_eq σ y]
    exact ⟨minpoly.ne_zero ((hy.map σ).tower_top), minpoly.aeval _ _⟩
  let s := fin.toFinset
  have mem (x : E) : x ∈ s ↔ ∃ σ : E ≃ₐ[F] E, σ y = x := fin.mem_toFinset
  have act (σ : E ≃ₐ[F] E) (x : E) (hx : x ∈ s) : σ x ∈ s := by
    obtain ⟨τ, rfl⟩ := (mem x).mp hx
    exact (mem _).mpr ⟨τ.trans σ, rfl⟩
  let z := ∏ x ∈ s, x
  have fixed (σ : E ≃ₐ[F] E) : σ z = z := by
    unfold z
    rw [map_prod]
    apply Finset.prod_bij (fun x _ => σ x) (act σ)
    · exact fun _ _ _ _ e => σ.injective e
    · exact fun x hx => ⟨σ.symm x, act σ.symm x hx, σ.apply_symm_apply x⟩
    · exact fun _ _ => rfl
  have good : IsIntegral A z ∧ z ≠ 0 ∧ P z := by
    refine Finset.prod_induction_nonempty (fun x => x)
      (fun x => IsIntegral A x ∧ x ≠ 0 ∧ P x)
      (fun x x' h h' => ⟨h.1.mul h'.1, mul_ne_zero h.2.1 h'.2.1, mul x x' h.2.2 h'.2.2⟩)
      ⟨y, (mem y).mpr ⟨AlgEquiv.refl, rfl⟩⟩ ?_
    intro x hx
    obtain ⟨σ, rfl⟩ := (mem x).mp hx
    exact ⟨hy.map σ, (map_ne_zero_iff σ σ.injective).mpr ne, all σ⟩
  obtain ⟨w,hw⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed z).mpr fixed
  have iw : IsIntegral A w := by
    apply (isIntegral_algHom_iff (IsScalarTower.toAlgHom A F E) (algebraMap F E).injective).mp
    rw [IsScalarTower.toAlgHom_apply, hw]
    exact good.1
  obtain ⟨c,hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp iw
  have e : algebraMap A E c = z := by rw [IsScalarTower.algebraMap_apply A F E, hc, hw]
  refine ⟨c, fun h => good.2.1 ?_, e.symm ▸ good.2.2⟩
  rw [← e, h, map_zero]

end ThreePlane.Place.Scale
