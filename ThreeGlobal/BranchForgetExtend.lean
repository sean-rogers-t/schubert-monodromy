module

public import ThreeGlobal.BranchForgetPolynomial

/-!
# Enlarging the affine parameter list

A divisorial place of a coordinate block extends to the full affine
space by adjoining residue indeterminates. A prolongation of inertia
can realize the prescribed automorphism on every algebraic label.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

namespace Branch

open MvPolynomial ThreePlane.Cover ThreePlane.Pair
open scoped IntermediateField.algebraAdjoinAdjoin

variable {K L Ω A E I J : Type} [Field K] [Field L] [Field Ω] [CommRing A]
    [Field E] [Algebra K L] [Algebra K Ω] [Algebra K A] [Algebra K E]

theorem height_sum [Algebra Ω E] [IsScalarTower K Ω E] [Finite I] [Finite J]
    {t : I → Ω} (ht : (entryIdeal K t).height = 1)
    {e : J → E} (he : AlgebraicIndependent Ω e) :
    (entryIdeal K (Sum.elim (algebraMap Ω E ∘ t) e)).height = 1 := by
  let i := IsScalarTower.toAlgHom K Ω E
  let d := (Algebra.trdeg K (coordField K t)).toNat
  let x := Sum.elim (algebraMap Ω E ∘ t) e
  obtain ⟨u,hu⟩ := entries_independent_selection K t
  have h : AlgebraicIndependent K (i ∘ (t ∘ u)) := hu.map i.injective.injOn
  let v : J ⊕ Fin d → I ⊕ J := Sum.elim Sum.inr (Sum.inl ∘ u)
  have hv : AlgebraicIndependent K (x ∘ v) := by
    have ev : x ∘ v = Sum.elim e (i ∘ (t ∘ u)) := by funext k; cases k <;> rfl
    rw [ev]
    exact h.sumElim_of_tower (Set.range_comp_subset_range _ _) he
  have lo := entries_trdeg_lower_bound v hv
  rw [Nat.card_sum,Nat.card_fin] at lo
  have hi : ¬ AlgebraicIndependent K x := by
    intro a
    have hu : AlgebraicIndependent K t := AlgebraicIndependent.of_comp i
      (a.comp Sum.inl Sum.inl_injective)
    exact Ideal.ne_bot_of_height_eq_one ht (algebraicIndependent_iff_ker_eq_bot.mp hu)
  have up := not_le.mp (mt entries_independent_of_full_trdeg hi)
  have hc : Nat.card I = d+1 := entryIdeal_height_eq_one_iff.mp ht
  apply entryIdeal_height_eq_one_iff.mpr
  change Nat.card (I ⊕ J) = (Algebra.trdeg K (coordField K x)).toNat + 1
  rw [Nat.card_sum] at up ⊢
  unfold coordField
  omega

theorem independent_sum {x : I → L} {y : J → L}
    (hi : AlgebraicIndependent K (Sum.elim x y)) :
    AlgebraicIndependent (algebraicClosure (coordField K x) L) y := by
  have h := (AlgebraicIndependent.sumElim_iff.mp (Independent.reverse hi)).2
  let A := Algebra.adjoin K (Set.range x)
  let F := coordField K x
  have : Algebra.IsAlgebraic A F :=
    ⟨fun z => (IsFractionRing.isAlgebraic_iff A F F).mpr (isAlgebraic_algebraMap z)⟩
  exact (h.extendScalars F).extendScalars (algebraicClosure F L)

theorem as_sum [Finite I] [Finite J] [CharZero K] [IsAlgClosed K] [IsAlgClosed L]
    {x : I → L} {y : J → L} (hi : AlgebraicIndependent K (Sum.elim x y))
    (σ : L ≃ₐ[coordField K x] L) :
    ∃ τ : L ≃ₐ[coordField K (Sum.elim x y)] L,
      (∀ z, IsAlgebraic (coordField K x) z → τ z = σ z) ∧ ∀ j, τ (y j) = y j := by
  obtain ⟨f,hf,e⟩ := independent_action hi (σ.restrictScalars K)
    (fun i => σ.commutes (fieldEntries K x i))
  have a (z) (hz : IsAlgebraic (coordField K x) z) : f z = σ z :=
    hf z ((IsFractionRing.isAlgebraic_iff (Algebra.adjoin K (Set.range x))
      (coordField K x) L).mpr hz)
  have b (j) : f (y j) = y j := e _ (isAlgebraic_algebraMap (A := L)
    (⟨y j,Algebra.subset_adjoin ⟨j,rfl⟩⟩ : Algebra.adjoin K (Set.range y)))
  let F := coordField K (Sum.elim x y)
  have eq : f.toAlgHom.comp F.val = F.val := by
    apply IntermediateField.adjoin_algHom_ext K
    rintro _ ⟨i | j,rfl⟩
    · exact (a _ (isAlgebraic_algebraMap (A := L) (fieldEntries K x i))).trans
        (σ.commutes (fieldEntries K x i))
    exact b j
  exact ⟨AlgEquiv.ofCommutes f.toRingEquiv (fun z => DFunLike.congr_fun eq z),a,b⟩

/-- Keep the center on the chosen block and the prescribed action on
its algebraic closure when adjoining independent indeterminates. -/
theorem inertia_sum [Fintype I] [Fintype J] [CharZero K] [IsAlgClosed K] [IsAlgClosed L]
    {x : I → L} {y : J → L} (hi : AlgebraicIndependent K (Sum.elim x y))
    {t : I → E} {σ : L ≃ₐ[coordField K x] L} (hs : σ ∈ inertiaAt K x t) :
    ∃ (T : Type) (_ : Field T) (_ : Algebra K T) (v : I ⊕ J → T),
      entryIdeal K (v ∘ Sum.inl) = entryIdeal K t ∧
      ∃ τ ∈ inertiaAt K (Sum.elim x y) v, ∀ z, IsAlgebraic (coordField K x) z → τ z = σ z := by
  obtain ⟨A,_,_,_,Ω,_,_,j,ρ,u,hj,ha,total,hc,hu,hu',lift⟩ := algebraic_model hs
  obtain ⟨σ',agree,fix⟩ := as_sum hi σ
  obtain ⟨f,hf,fc,fx⟩ := gauss_generic j hj ha (independent_sum hi)
  obtain ⟨T,_,_,_,_,e,he⟩ := new_variables K Ω J
  obtain ⟨w,wc,wx,hw⟩ := gauss_special ρ he
  let s := σ'.restrictScalars K
  have hs' (a) : ∃ b, j b = s (j a) ∧ ρ b = ρ a := by
    obtain ⟨b,hb,eb⟩ := lift a
    exact ⟨b,hb.trans (agree _ (ha a)).symm,eb⟩
  have hsx (i) : s (f (X i)) = f (X i) := by rw [fx]; exact fix i
  obtain ⟨v,hv,ev,lv⟩ := gauss_localize f hf w s (gauss_lift j ρ f w s hs' fc wc hsx)
  let B := MvPolynomial J A
  let R := AtValue w.toRingHom
  let l := algebraMap B R
  let r := localAugment w
  have er (p) : r (l p) = w p := DFunLike.congr_fun (localValue_comp _) p
  let b : I ⊕ J → R := Sum.elim (l ∘ C ∘ u) (l ∘ X)
  have eb : v ∘ b = Sum.elim x y := by
    funext k
    rcases k with i | i
    · exact (ev _).trans ((fc _).trans (congrFun hu i))
    exact (ev _).trans (fx i)
  have rb : r ∘ b = Sum.elim (algebraMap Ω T ∘ (ρ ∘ u)) e := by
    funext k
    rcases k with i | i
    · exact (er _).trans (wc _)
    exact (er _).trans (wx i)
  have rt : (entryIdeal K (ρ ∘ u)).height = 1 := by rw [hu']; exact inertiaAt_height hs
  have rt' : (entryIdeal K (r ∘ b)).height = 1 := by rw [rb]; exact height_sum rt he
  have tt : entryIdeal K ((r ∘ b) ∘ Sum.inl) = entryIdeal K t := by
    rw [rb]
    exact (entryIdeal_map (ρ ∘ u) (IsScalarTower.toAlgHom K Ω T)).trans hu'
  obtain ⟨τ,hτ,hagree⟩ := inertiaAt_of_partial hi v hv (gauss_total total w.toRingHom hw)
    r b eb rt' (σ := σ') lv
  refine ⟨T,inferInstance,inferInstance,r ∘ b,tt,τ,hτ,?_⟩
  intro z hz
  have em (a) : j a ∈ Subfield.closure (Set.range v) :=
    Subfield.subset_closure ⟨l (C a),(ev _).trans (fc a)⟩
  have hm : z ∈ Subfield.closure (Set.range v) := by
    rcases hc z hz with ⟨a,h⟩ | ⟨a,h⟩
    · exact h ▸ em a
    simpa using (Subfield.closure (Set.range v)).inv_mem
      (show z⁻¹ ∈ Subfield.closure (Set.range v) from h ▸ em a)
  have le : coordField K x ≤ coordField K (Sum.elim x y) :=
    IntermediateField.adjoin.mono _ _ _ (by
      rintro _ ⟨i,rfl⟩
      exact ⟨Sum.inl i,rfl⟩)
  let D := coordField K x
  let G := coordField K (Sum.elim x y)
  let : Algebra D G := (IntermediateField.inclusion le).toRingHom.toAlgebra
  have : IsScalarTower D G L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (hagree z hm (hz.tower_top G)).trans (agree z hz)

end Branch

end ThreePlane.Exchange
