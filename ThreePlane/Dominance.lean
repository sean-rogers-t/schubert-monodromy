module

public import ThreePlane.Balance

/-!
Transfer a dimension bound from an independently chosen tuple of flag steps
to the special solution H. The existence hypothesis uses proper dominance
of the original enumerative problem only through the specified steps.
-/

@[expose] public section
noncomputable section

namespace ThreePlane

open Module

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- A necessary consequence of proper dominance at a solution with exact
intersection ranks. Each selected step can be prescribed independently. -/
def DominatesSteps (H : Submodule F V) (P : ι → Submodule F V) : Prop :=
  ∀ R : ι → Submodule F V, (∀ i, finrank F (R i) = finrank F (P i)) →
    ∃ H' : Submodule F V, finrank F H' = finrank F H ∧
      ∀ i, finrank F ↥(H ⊓ P i) ≤ finrank F ↥(H' ⊓ R i)

/-- Simultaneous residue map restricted to H with each codomain also
restricted to the attainable residues in that coordinate. -/
def residues (H : Submodule F V) (P : ι → Submodule F V) :
    H →ₗ[F] (∀ i, ↥(H.map (P i).mkQ)) :=
  LinearMap.pi fun i => LinearMap.codRestrict _ ((P i).mkQ.domRestrict H)
    fun h => Submodule.mem_map.mpr ⟨h, h.property, rfl⟩

theorem residues_eq {H : Submodule F V} {P : ι → Submodule F V}
    (h : H) (i : ι) : (residues H P h i).val = (P i).mkQ h := rfl

variable [FiniteDimensional F V]

lemma residue_rank (H P : Submodule F V) :
    finrank F (H.map P.mkQ) + finrank F ↥(H ⊓ P) = finrank F H := by
  have hk : LinearMap.ker (P.mkQ.domRestrict H) = (H ⊓ P).comap H.subtype := by
    ext x
    change P.mkQ x.val = 0 ↔ x.val ∈ H ∧ x.val ∈ P
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, and_iff_right x.property]
  have hh := (P.mkQ.domRestrict H).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, hk, (Submodule.comapSubtypeEquivOfLe
    (show H ⊓ P ≤ H from inf_le_left)).finrank_eq] at hh
  exact hh

variable [Fintype ι]

lemma independent_steps (P : ι → Submodule F V)
    (hb : finrank F V = ∑ i, finrank F (V ⧸ P i)) :
    ∃ R : ι → Submodule F V, (∀ i, finrank F (R i) = finrank F (P i)) ∧
      ∀ v, (∀ i, v ∈ R i) → v = 0 := by
  classical
  let g : V ≃ₗ[F] (∀ i, V ⧸ P i) :=
    LinearEquiv.ofFinrankEq _ _ (hb.trans (finrank_pi_fintype F).symm)
  let f (i : ι) : V →ₗ[F] V ⧸ P i := (LinearMap.proj i).comp g.toLinearMap
  refine ⟨fun i => LinearMap.ker (f i), ?_, ?_⟩
  · intro i
    have hs : Function.Surjective (f i) := (LinearMap.proj_surjective (R := F) i).comp g.surjective
    have hr := (f i).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs, finrank_top] at hr
    exact Nat.add_left_cancel (hr.trans (P i).finrank_quotient_add_finrank.symm)
  · intro v hv
    apply g.injective
    rw [map_zero]
    exact funext fun i => hv i

variable {H : Submodule F V} {P : ι → Submodule F V}

/-- The T ≥ k step in the conormal argument. -/
theorem DominatesSteps.bound (hd : DominatesSteps H P)
    (hb : finrank F V = ∑ i, finrank F (V ⧸ P i)) :
    finrank F H ≤ ∑ i, finrank F (H.map (P i).mkQ) := by
  obtain ⟨R, hr, h0⟩ := independent_steps P hb
  obtain ⟨H', hh, hmeet⟩ := hd R hr
  have hinj : Function.Injective (residues H' R) := by
    intro x y h
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply h0
    intro i
    exact (Submodule.Quotient.eq (R i)).mp (congrArg Subtype.val (congrFun h i))
  have hx := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_pi_fintype, hh] at hx
  refine hx.trans (Finset.sum_le_sum fun i _ => ?_)
  have h₁ := residue_rank H' (R i)
  have h₂ := residue_rank H (P i)
  have h₃ := hmeet i
  omega

/-- The target has compatible H-residues that do not lift inside H.
A nonzero common vector and the lower bound on T suffice. -/
theorem missing_residues (hb : finrank F H ≤ ∑ i, finrank F (H.map (P i).mkQ))
    {e : V} (he : e ≠ 0) (hh : e ∈ H) (hp : ∀ i, e ∈ P i) :
    ∃ t : ι → V, (∀ i, t i ∈ H) ∧ ¬∃ x ∈ H, ∀ i, x - t i ∈ P i := by
  classical
  have hn : ¬ Function.Surjective (residues H P) := by
    intro hs
    have hr := LinearMap.finrank_le_finrank_of_surjective hs
    have heq : finrank F H = finrank F (∀ i, ↥(H.map (P i).mkQ)) := by
      refine le_antisymm ?_ hr
      rwa [finrank_pi_fintype]
    have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mpr hs
    have hv : residues H P ⟨e, hh⟩ = 0 := by
      funext i
      exact Subtype.ext ((Submodule.Quotient.mk_eq_zero (P i)).mpr (hp i))
    exact he (congrArg Subtype.val (hinj (hv.trans (map_zero _).symm)))
  unfold Function.Surjective at hn
  obtain ⟨y, hy⟩ := not_forall.mp hn
  choose t ht ht' using fun i => Submodule.mem_map.mp (y i).property
  refine ⟨t, ht, ?_⟩
  rintro ⟨x, hx, h⟩
  apply hy
  refine ⟨⟨x, hx⟩, ?_⟩
  funext i
  exact Subtype.ext (((Submodule.Quotient.eq (P i)).mpr (h i)).trans (ht' i))

end ThreePlane
