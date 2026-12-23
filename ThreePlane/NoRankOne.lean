module

public import ThreePlane.Cut
public import ThreePlane.ReferenceLine
public import ThreePlane.IndependentRows
public import ThreePlane.IndependentDual
public import ThreePlane.SecondOrder

/-!
Rank-one vertical tangents cannot persist above a divisor. We compare
two opposite cuts of the flags with a single noncritical configuration.
No finiteness hypothesis on the fiber is needed.
-/

@[expose] public section
noncomputable section

namespace ThreePlane

open Module

variable {F V ι J : Type*} [Field F] [AddCommGroup V] [Module F V]
  [Fintype ι] [FiniteDimensional F V]
variable {F' V' : Type*} [Field F'] [AddCommGroup V'] [Module F' V']
  [FiniteDimensional F' V']
variable {H E : Submodule F V} {U : ι → J → Submodule F V}
  {H' : Submodule F' V'} {U' : ι → J → Submodule F' V'}
  {X : End F V} [LinearOrder J] [Finite J]

theorem CriticalAt.no_fixed_hyperplane
    (hx : CriticalAt H U X) (m : DivisorMotion H U) (h : Expected H U)
    (h0 : ¬ Critical H' U') (hm : ∀ i, Monotone (U' i))
    (hk : finrank F H = finrank F' H')
    (hd : finrank F H.dualAnnihilator = finrank F' H'.dualAnnihilator)
    (hkij : ∀ i j, finrank F ↥(H ⊓ U i j) = finrank F' ↥(H' ⊓ U' i j))
    (hdij : ∀ i j, finrank F (H ⊔ U i j : Submodule F V).dualAnnihilator =
      finrank F' (H' ⊔ U' i j : Submodule F' V').dualAnnihilator)
    (he : E ≤ H) (hh : finrank F H ≤ finrank F E + 1) (hxE : E.map X ≤ H) :
    False := by
  obtain ⟨r,s,hr,hs,hc⟩ := flag_cut (fun i j => H ⊓ U i j ≤ E)
  let R := selectStep U r ⊥
  let S := selectStep U s ⊤
  let K := fun i => H' ⊓ selectStep U' r ⊥ i
  let D := fun i => (H' ⊔ selectStep U' s ⊤ i : Submodule F' V').dualAnnihilator
  have kill (i) (x : V) (hv : x ∈ H ⊓ R i) : X x ∈ H := by
    have hl : H ⊓ R i ≤ E := by
      unfold R selectStep
      cases hri : r i with
      | none => simp
      | some j => exact hr i j hri
    exact hxE (Submodule.mem_map.mpr ⟨x, hl hv, rfl⟩)
  have lands (i) : ∀ x ∈ H, X x ∈ H ⊔ S i := by
    unfold S selectStep
    cases hsi : s i with
    | none => simp
    | some j => exact hyperplane_image he hh (hs i j hsi) hxE (hx.vertical i j)
  have hl := hx.independent_rows m h (selected_step U r ⊥) kill
  have ht := hx.independent_output m h (selected_step U s ⊤) lands
  have hR (i : ι) : finrank F ↥(H ⊓ selectStep U r ⊥ i) = finrank F' (K i) := by
    unfold K selectStep
    cases r i with
    | none =>
      change finrank F ↥(H ⊓ ⊥) = finrank F' ↥(H' ⊓ ⊥)
      rw [inf_bot_eq, inf_bot_eq, finrank_bot, finrank_bot]
    | some j => exact hkij i j
  have hS (i : ι) : finrank F (H ⊔ selectStep U s ⊤ i : Submodule F V).dualAnnihilator =
      finrank F' (D i) := by
    unfold D selectStep
    cases s i with
    | none =>
      change finrank F (H ⊔ ⊤ : Submodule F V).dualAnnihilator =
        finrank F' (H' ⊔ ⊤ : Submodule F' V').dualAnnihilator
      rw [sup_top_eq, sup_top_eq, Submodule.dualAnnihilator_top,
        Submodule.dualAnnihilator_top, finrank_bot, finrank_bot]
    | some j => exact hdij i j
  simp_rw [hR, hk] at hl
  simp_rw [hS, hd] at ht
  have cover : ∀ i j, H' ⊓ U' i j ≤ K i ∨ (H' ⊔ U' i j).dualAnnihilator ≤ D i := by
    intro i j
    rcases hc i j with ⟨l,heq,hjl⟩ | ⟨l,heq,hlj⟩
    · left
      unfold K selectStep
      rw [heq]
      exact inf_le_inf_left _ (hm i hjl)
    right
    unfold D selectStep
    rw [heq]
    exact Submodule.dualAnnihilator_anti (sup_le_sup_left (hm i hlj) _)
  exact (reference_line_bound h0 cover).elim (not_le.mpr hl) (not_le.mpr ht)


/-- Any nontrivial vertical tangent has Grassmannian rank at least two
as a linear map from H to V/H. This is different from the dimension of
the space of such tangents, which is one. -/
theorem CriticalAt.rank_ge_two
    (hx : CriticalAt H U X) (m : DivisorMotion H U) (h : Expected H U)
    (h0 : ¬ Critical H' U') (hm : ∀ i, Monotone (U' i))
    (hk : finrank F H = finrank F' H')
    (hd : finrank F H.dualAnnihilator = finrank F' H'.dualAnnihilator)
    (hkij : ∀ i j, finrank F ↥(H ⊓ U i j) = finrank F' ↥(H' ⊓ U' i j))
    (hdij : ∀ i j, finrank F (H ⊔ U i j : Submodule F V).dualAnnihilator =
      finrank F' (H' ⊔ U' i j : Submodule F' V').dualAnnihilator) :
    2 ≤ finrank F (action H X).range := by
  by_contra hlow
  let K := (action H X).ker
  let E := K.map H.subtype
  have he : E ≤ H := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have hdim : finrank F H ≤ finrank F E + 1 := by
    have hn := (action H X).finrank_range_add_finrank_ker
    have heq : finrank F (action H X).ker = finrank F E :=
      (Submodule.equivSubtypeMap H K).finrank_eq
    omega
  apply hx.no_fixed_hyperplane m h h0 hm hk hd hkij hdij he hdim
  rintro _ ⟨_, ⟨x,hx',rfl⟩, rfl⟩
  exact (Submodule.Quotient.mk_eq_zero H).mp hx'

end ThreePlane
