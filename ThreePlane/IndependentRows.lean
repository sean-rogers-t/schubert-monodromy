module

public import ThreePlane.Critical

/-!
# Independence of selected intersections killed by a critical velocity

A relation persists under the lifted stabilizer motions. Moving a single
nonzero summand arbitrarily in H would force the velocity to vanish on H.
-/

@[expose] public section
noncomputable section

namespace ThreePlane

open Module

variable {F V ι J : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype ι]
variable {H : Submodule F V} {U : ι → J → Submodule F V} {P : ι → Submodule F V}
  {X : End F V}

variable [FiniteDimensional F V]

/-- Any zero-sum family in the selected intersections is trivial when the
critical Grassmannian velocity kills each intersection. Bottom skips an input. -/
theorem CriticalAt.row_relation (hx : CriticalAt H U X) (m : DivisorMotion H U)
    (h : Expected H U) (sel : ∀ i, P i = ⊥ ∨ ∃ j, P i = U i j)
    (kill : ∀ i, ∀ x ∈ H ⊓ P i, X x ∈ H)
    {v : ι → V} (hv : ∀ i, v i ∈ H ⊓ P i) (hz : ∑ i, v i = 0) :
    ∀ i, v i = 0 := by
  classical
  intro a
  by_contra ha
  obtain ⟨α, hα, _⟩ := separator (U := (⊥ : Submodule F V)) (x := v a) (by simpa using ha)
  apply hx.2
  apply action_eq_zero.mpr
  intro x hxh
  let Y : ι → End F V := fun i => if i = a then α.smulRight x else 0
  have hy : ∀ i, ∀ w ∈ H, Y i w ∈ H := by
    intro i w _
    by_cases hi : i = a
    · simpa [Y, hi] using H.smul_mem (α w) hxh
    · simp [Y, hi]
  have hsum : ∑ i, Y i (v i) = x := by
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
    · simp [Y, hα]
    · intro i _ hi
      simp [Y, hi]
  obtain ⟨D, c, hH, hP⟩ := hx.stabilizer_lift m h Y hy
  have hdiff (i : ι) : D.vec (v i) - Y i (v i) ∈ H ⊓ P i := by
    have hw : D.vec (v i) ∈ H := by
      have hw' := hH (v i) (hv i).1
      rw [LinearMap.smul_apply] at hw'
      exact (H.sub_mem_iff_left (H.smul_mem c (kill i _ (hv i)))).mp hw'
    refine ⟨H.sub_mem hw (hy i _ (hv i).1), ?_⟩
    have hp : v i ∈ P i := (hv i).2
    rcases sel i with hi | ⟨j, hi⟩
    · rw [hi, Submodule.mem_bot] at hp
      simp [hp]
    · rw [hi] at hp ⊢
      exact hP i j _ hp
  have hs : (∑ i, X (D.vec (v i) - Y i (v i))) ∈ H :=
    H.sum_mem fun i _ => kill i _ (hdiff i)
  rwa [← map_sum, Finset.sum_sub_distrib, ← map_sum, hz, map_zero, hsum, zero_sub,
    map_neg, H.neg_mem_iff] at hs

/-- The selected intersections form a direct sum strictly inside H. -/
theorem CriticalAt.independent_rows (hx : CriticalAt H U X) (m : DivisorMotion H U)
    (h : Expected H U) (sel : ∀ i, P i = ⊥ ∨ ∃ j, P i = U i j)
    (kill : ∀ i, ∀ x ∈ H ⊓ P i, X x ∈ H) :
    (∑ i, finrank F ↥(H ⊓ P i)) < finrank F H := by
  let S : ((i : ι) → ↥(H ⊓ P i)) →ₗ[F] V :=
    { toFun := fun v => ∑ i, (v i : V)
      map_add' := fun _ _ => Finset.sum_add_distrib
      map_smul' := fun _ _ => Finset.smul_sum.symm }
  have hinj : Function.Injective S := by
    apply (injective_iff_map_eq_zero S).mpr
    intro v hv
    have hz := hx.row_relation m h sel kill (v := fun i => (v i : V))
      (fun i => (v i).property) hv
    exact funext fun i => Subtype.ext (hz i)
  have hlt : S.range < H := by
    refine lt_of_le_not_ge ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact H.sum_mem fun i _ => (v i).property.1
    · intro he
      apply hx.2
      apply action_eq_zero.mpr
      intro x hxH
      obtain ⟨v, rfl⟩ := he hxH
      change X (∑ i, (v i : V)) ∈ H
      rw [map_sum]
      exact H.sum_mem fun i _ => kill i _ (v i).property
  have hd := Submodule.finrank_lt_finrank_of_lt hlt
  rwa [LinearMap.finrank_range_of_inj hinj, finrank_pi_fintype] at hd

end ThreePlane
