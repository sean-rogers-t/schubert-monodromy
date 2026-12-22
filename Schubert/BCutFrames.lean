module

public import Schubert.BCutData
public import Schubert.PenAvoidGood
public import Schubert.IntrinsicVelocity

@[expose] public section

/-! # General transverse cuts in coordinates

All input frame columns can be varied independently for the relaxed problem.
An affine family of frames passing through a suitable target therefore
provides a principal neighborhood with the required numerical count.
-/

noncomputable section
namespace Schubert.BCut
open PenFlag Intrinsic Module FrameInputs FrameMap LinearMap MvPolynomial
open scoped Classical

variable {α β ι J : Type} [Fintype α] [Fintype β] {a : ι → ℕ}

abbrev Matrices (α β : Type) [Fintype β] {ι : Type} (b : ι → ℕ) :=
  Columns ℂ α β (fun j => Fintype.card β - b j)

private theorem pull_affine [Fintype J] {I : Type} (L : (J → ℂ) →ₗ[ℂ] (I → ℂ))
    (c : I → ℂ) (p : MvPolynomial I ℂ) :
    ∃ q : MvPolynomial J ℂ, ∀ x, aeval x q = aeval (L x + c) p := by
  obtain ⟨q,hq⟩ := PenZariski.pull_linear L (aeval (fun i => X i + C (c i)) p)
  refine ⟨q,fun x => ?_⟩
  rw [hq,comp_aeval_apply]
  congr 2
  funext i
  simp

variable [Fintype ι] [Fintype J]
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (pos : ∀ j, 0 < a j) (cap : ∀ j, a j ≤ Fintype.card β)
    (total : ∑ j, a j = Fintype.card α * Fintype.card β)

include hk hm cap total in
/-- The list may contain a zero part. The target of the affine family can
be chosen before deciding which columns to hold fixed. -/
theorem counted_at :
    ∃ M : Matrices α β a, ∀ (L : (J → ℂ) →ₗ[ℂ] Matrices α β a) (c : Matrices α β a)
      (x : J → ℂ), L x + c = M →
      ∃ p : MvPolynomial J ℂ, p ≠ 0 ∧
        ∀ y, aeval y p ≠ 0 → Counted a (fun j => range ((L y + c) j)) := by
  obtain ⟨p,hp,good⟩ := PenAvoid.nonempty_good hk hm cap total
  let q := MvPolynomial.map (algebraMap ℚ ℂ) p
  have nq : q ≠ 0 := fun e => hp (MvPolynomial.map_injective _ (algebraMap ℚ ℂ).injective
    (e.trans (map_zero _).symm))
  obtain ⟨u,hu⟩ : ∃ u, eval u q ≠ 0 := by
    by_contra! he
    exact nq (MvPolynomial.funext fun u => (he u).trans (map_zero _).symm)
  let e : Matrices α β a ≃ₗ[ℂ] (TgtIdx α β a → ℂ) :=
    (frameEquiv ℂ α β _).symm.trans tEquiv
  refine ⟨e.symm u,fun L c x hx => ?_⟩
  obtain ⟨r,hr⟩ := pull_affine (e.toLinearMap.comp L) (e c) q
  have eq (z) : aeval z r = aeval (e (L z + c)) p := by
    rw [hr,comp_apply,LinearEquiv.coe_toLinearMap,← map_add,aeval_eq_eval,eval_map]
    rfl
  refine ⟨r,fun h => hu ?_,fun y hy => ?_⟩
  · have ne := eq x
    rw [h,map_zero,hx,LinearEquiv.apply_symm_apply] at ne
    rw [show q = _ from rfl,eval_map]
    exact ne.symm
  rw [eq] at hy
  obtain ⟨inj,tr⟩ := good _ hy
  let F := (tEquiv (a:=a)).symm (e (L y + c))
  have hf : frame F = L y + c := by
    unfold F e
    rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,frame_frameEquiv_symm]
  have ee : (fun j => range ((L y + c) j)) = Global.underlying (inputPoints F inj) := by
    rw [← hf]
    rfl
  rw [ee]
  obtain ⟨fin,num⟩ := Divisorial.transverse_count ℂ hk hm cap total (inputPoints F inj) tr
  rw [Special.count hk hm cap total ℂ] at num
  refine ⟨?_,fin,num,fun H => (tr H).1,fun H => (tr H).2⟩
  intro j
  change finrank ℂ (range (frame F j)) = _
  rw [finrank_range_of_inj (inj j),finrank_prod,finrank_self,finrank_pi,Fintype.card_fin]

omit [Fintype α] [Fintype ι] in
include pos cap in
/-- Reading independent flag representatives onto frames for the relaxed tuple
is a surjective linear operation. -/
theorem read_reduced (i : ι) :
    ∃ L : (Coeff α β a → ℂ) →ₗ[ℂ] Matrices α β (reduced a i), Function.Surjective L ∧
      ∀ (x v : TgtIdx α β a → ℂ) (h : Adapted i x v) (j : ι),
        range (L (Sum.elim x v) j) = W (flagOf i x v h) j := by
  let D (j : ι) := ℂ × (Fin (Fintype.card β - reduced a i j) → ℂ)
  let A (j : ι) := ℂ × (Fin (Fintype.card β - a j) → ℂ)
  let E (j : ι) (e : j = i) : D j ≃ₗ[ℂ] (ℂ × A i) :=
    LinearEquiv.ofFinrankEq _ _ (by
      subst j
      unfold D A
      rw [finrank_prod,finrank_prod,finrank_prod,finrank_self,finrank_pi,finrank_pi,
        Fintype.card_fin,Fintype.card_fin,reduced,ite_eq_left rfl]
      have := pos i
      have := cap i
      omega)
  let F (j : {j // j ≠ i}) : D j.val ≃ₗ[ℂ] A j.val :=
    LinearEquiv.ofFinrankEq _ _ (by
      unfold D A
      rw [finrank_prod,finrank_prod,finrank_pi,finrank_pi,Fintype.card_fin,Fintype.card_fin,
        reduced,ite_eq_right j.property])
  let C : FrameData ℂ α β a i →ₗ[ℂ] Matrices α β (reduced a i) :=
    { toFun q j := if e : j = i then q.1.comp (E j e).toLinearMap
        else (q.2 ⟨j,e⟩).comp (F ⟨j,e⟩).toLinearMap
      map_add' := by
        intro p q
        funext j
        by_cases hj : j = i <;> simp [hj] <;> rfl
      map_smul' := by
        intro s q
        funext j
        by_cases hj : j = i <;> simp [hj] <;> rfl }
  refine ⟨C.comp (readFrames i),?_,?_⟩
  · refine Function.Surjective.comp (g:=C) ?_ (read_surjective i)
    intro M
    refine ⟨((M i).comp (E i rfl).symm.toLinearMap,
      fun j => (M j.val).comp (F j).symm.toLinearMap),?_⟩
    funext j
    apply LinearMap.ext
    intro u
    by_cases hj : j = i
    · subst j
      simp [C]
    · simp [C,hj]
  · intro x v h j
    rw [comp_apply,read_elim]
    by_cases hj : j = i
    · subst j
      simp only [C,coe_mk,AddHom.coe_mk,dite_true]
      rw [range_comp_of_range_eq_top _ (range_eq_top.mpr (E i rfl).surjective)]
      simp [W,flagOf]
    · simp only [C,coe_mk,AddHom.coe_mk,dite_eq_right hj]
      rw [range_comp_of_range_eq_top _ (range_eq_top.mpr (F ⟨j,hj⟩).surjective)]
      simp [W,hj,flagOf,planes]

end Schubert.BCut
