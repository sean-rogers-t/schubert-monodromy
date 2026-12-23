module

public import ThreePlane.Critical

/-!
If the entire critical velocity lands in H + Pᵢ for selected steps, the
annihilators of those sums are independent. This works in arbitrary rank
and does not require a finite fiber.
-/

@[expose] public section
noncomputable section

namespace ThreePlane

open Module

variable {F V ι J : Type*} [Field F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] [Fintype ι]
  {H : Submodule F V} {U : ι → J → Submodule F V} {X : End F V}
  {P : ι → Submodule F V}

omit [FiniteDimensional F V] [Fintype ι] in
lemma CriticalAt.outside (hx : CriticalAt H U X) : ∃ x ∈ H, X x ∉ H := by
  by_contra! hn
  exact hx.2 (action_eq_zero.mpr hn)

/-- Prescribed residues of a velocity in the spaces V/(H + Pᵢ) can all
be met by a single vector. -/
theorem CriticalAt.lift_output (hx : CriticalAt H U X)
    (m : DivisorMotion H U) (h : Expected H U)
    (sel : ∀ i, P i = ⊤ ∨ ∃ j, P i = U i j)
    (lands : ∀ i, ∀ x ∈ H, X x ∈ H ⊔ P i)
    (w : ι → V) : ∃ u, ∀ i, u - w i ∈ H ⊔ P i := by
  obtain ⟨v, hv, hne⟩ := hx.outside
  obtain ⟨β, hb, h0⟩ := separator hne
  let Y : ι → End F V := fun i => β.smulRight (w i)
  have hy : ∀ i, ∀ x ∈ H, Y i x ∈ H := by
    intro i x hh
    simp [Y, h0 x hh]
  obtain ⟨D, c, hdH, hdP⟩ := hx.stabilizer_lift m h Y hy
  refine ⟨D.vec (X v), fun i => ?_⟩
  rcases sel i with ht | ⟨j, hj⟩
  · simp [ht]
  obtain ⟨a, ha, b, hbp, hab⟩ := Submodule.mem_sup.mp (lands i v hv)
  have h₁ : D.vec a - c • X a ∈ H ⊔ P i := (le_sup_left : H ≤ H ⊔ P i) (hdH a ha)
  have h₂ : D.vec a ∈ H ⊔ P i := by
    simpa using (H ⊔ P i).add_mem h₁ ((H ⊔ P i).smul_mem c (lands i _ ha))
  have h₃ : D.vec b - Y i b ∈ H ⊔ P i := by
    rw [hj] at hbp ⊢
    exact (le_sup_right : U i j ≤ H ⊔ U i j) (hdP i j b hbp)
  have hy0 : Y i (X v) = w i := by simp [Y, hb]
  rw [← hy0, ← hab, map_add, map_add, add_sub_add_comm]
  exact (H ⊔ P i).add_mem ((H ⊔ P i).sub_mem h₂ ((le_sup_left : H ≤ H ⊔ P i) (hy i a ha))) h₃

/-- The dual analogue of independence of the selected kernel subspaces.
The kernel of the simultaneous residue map contains H and a vector outside
H, so surjectivity gives a strict bound. -/
theorem CriticalAt.independent_output (hx : CriticalAt H U X)
    (m : DivisorMotion H U) (h : Expected H U)
    (sel : ∀ i, P i = ⊤ ∨ ∃ j, P i = U i j)
    (lands : ∀ i, ∀ x ∈ H, X x ∈ H ⊔ P i) :
    (∑ i, finrank F (H ⊔ P i : Submodule F V).dualAnnihilator) <
      finrank F H.dualAnnihilator := by
  classical
  let f : V →ₗ[F] (∀ i, V ⧸ (H ⊔ P i : Submodule F V)) :=
    LinearMap.pi fun i => (H ⊔ P i : Submodule F V).mkQ
  have hs : Function.Surjective f := by
    intro z
    choose w hw using fun i => (H ⊔ P i : Submodule F V).mkQ_surjective (z i)
    obtain ⟨u, hu⟩ := hx.lift_output m h sel lands w
    exact ⟨u, funext fun i => ((Submodule.Quotient.eq _).mpr (hu i)).trans (hw i)⟩
  have hk : H < LinearMap.ker f := by
    obtain ⟨v, hv, hn⟩ := hx.outside
    refine lt_of_le_not_ge ?_ (fun hl => hn (hl ?_))
    · intro v hh
      exact LinearMap.mem_ker.mpr (funext fun i => (Submodule.Quotient.mk_eq_zero _).mpr
        ((le_sup_left : H ≤ H ⊔ P i) hh))
    exact LinearMap.mem_ker.mpr (funext fun i =>
      (Submodule.Quotient.mk_eq_zero _).mpr (lands i v hv))
  have hr := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_pi_fintype] at hr
  have hd := Submodule.finrank_lt_finrank_of_lt hk
  have he (p : Submodule F V) : finrank F p.dualAnnihilator = finrank F (V ⧸ p) :=
    by
      have := Subspace.finrank_add_finrank_dualAnnihilator_eq p
      have := p.finrank_quotient_add_finrank
      omega
  simp_rw [he]
  have hq := H.finrank_quotient_add_finrank
  omega

end ThreePlane
