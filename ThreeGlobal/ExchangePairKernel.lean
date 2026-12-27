module

public import ThreeGlobal.ExchangeOrbitField

/-!
# Specializing extra algebraic coordinates

An evaluation that preserves independence of the base entries also
preserves all relations among any extra algebraic coordinates at
which it is defined.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open MvPolynomial

variable {K L F R I J : Type} [Field K] [Field L] [Field F] [CommRing R]
  [Algebra K L] [Algebra K R] [Algebra K F]

private theorem eval_comp (x : I → R) (j : R →ₐ[K] F) (p : MvPolynomial I K) :
    aeval (j ∘ x) p = j (aeval x p) :=
  DFunLike.congr_fun (comp_aeval x j).symm p

private theorem specialize_nonzero (x : I → R) (f : R →ₐ[K] L) (j : R →ₐ[K] F)
    (hj : Function.Injective j) (hi : AlgebraicIndependent K (f ∘ x)) {z : R}
    (ha : IsAlgebraic (Algebra.adjoin K (Set.range (j ∘ x))) (j z))
    (hz : j z ≠ 0) : f z ≠ 0 := by
  let S := Algebra.adjoin K (Set.range (j ∘ x))
  have hs : S ≤ j.range := Algebra.adjoin_le (by
    rintro _ ⟨a, rfl⟩
    exact ⟨x a, rfl⟩)
  obtain ⟨t, ht, c, hc, eq⟩ :=
    ha.exists_ne_zero_eq_adjoin_mul (mem_nonZeroDivisors_iff_ne_zero.mpr hz)
  have htj : t ∈ j.range := by
    clear eq
    induction ht using Algebra.adjoin_induction with
    | mem a h => obtain rfl : a = j z := h; exact ⟨z, rfl⟩
    | algebraMap r => exact hs r.property
    | add _ _ _ _ h h' => exact j.range.add_mem h h'
    | mul _ _ _ _ h h' => exact j.range.mul_mem h h'
  obtain ⟨u, rfl⟩ := (AlgHom.mem_range j).mp htj
  have hcm : c.val ∈ (aeval (R := K) (j ∘ x)).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact c.property
  obtain ⟨p, hp⟩ := (AlgHom.mem_range _).mp hcm
  rw [eval_comp] at hp
  have hp' : z * u = aeval (R := K) x p := by
    apply hj
    rw [map_mul, eq, hp]
    rfl
  intro h
  have hp0 : p = 0 := by
    apply hi
    rw [map_zero, eval_comp, ← hp', map_mul, h, zero_mul]
  exact hc (Subtype.ext (hp.symm.trans (by rw [hp0, map_zero, map_zero]; rfl)))

theorem specialized_kernel (x : I → R) (y : J → R) (f : R →ₐ[K] L) (j : R →ₐ[K] F)
    (hj : Function.Injective j) (hi : AlgebraicIndependent K (f ∘ x))
    (ha : ∀ t, IsAlgebraic (Algebra.adjoin K (Set.range (j ∘ x))) (j (y t))) :
    (aeval (R := K) (f ∘ Sum.elim x y)).ker = (aeval (R := K) (j ∘ Sum.elim x y)).ker := by
  let S := Algebra.adjoin K (Set.range (j ∘ x))
  ext p
  rw [RingHom.mem_ker, RingHom.mem_ker]
  have hm : aeval (R := K) (j ∘ Sum.elim x y) p ∈
      Algebra.adjoin K (Set.range (j ∘ Sum.elim x y)) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨p, rfl⟩
  have halg : IsAlgebraic S (aeval (R := K) (j ∘ Sum.elim x y) p) := by
    generalize aeval (R := K) (j ∘ Sum.elim x y) p = z at hm ⊢
    induction hm using Algebra.adjoin_induction with
    | mem a h =>
      obtain ⟨b | b, rfl⟩ := h
      · exact isAlgebraic_algebraMap (A := F)
          (⟨j (x b), Algebra.subset_adjoin ⟨b, rfl⟩⟩ : S)
      · exact ha b
    | algebraMap r => exact isAlgebraic_algebraMap (A := F) (⟨_, S.algebraMap_mem r⟩ : S)
    | add _ _ _ _ h h' => exact h.add h'
    | mul _ _ _ _ h h' => exact h.mul h'
  rw [eval_comp] at halg
  change aeval (R := K) (f ∘ Sum.elim x y) p = 0 ↔ aeval (R := K) (j ∘ Sum.elim x y) p = 0
  rw [eval_comp, eval_comp]
  exact ⟨fun h => Classical.byContradiction fun hn => specialize_nonzero x f j hj hi halg hn h,
    fun h => by rw [(map_eq_zero_iff j hj).mp h, map_zero]⟩

end ThreePlane.Exchange
