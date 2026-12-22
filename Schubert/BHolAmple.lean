module

public import Schubert.BHolRatio
public import Schubert.BHolSeparate

@[expose] public section

/-! # Enough functions with poles over infinity on the particular pencil -/

noncomputable section
namespace Schubert.BHol
open Filter Topology Module Intrinsic PenFlag OneInput BGen BCut BVal
open scoped Classical OnePoint

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ} {i : ι}
    {P : Flag ℂ α β a i} {d : ℕ} {C : Cover (Total P) d}
    (pos : ∀ j, 0 < a j) (cap : ∀ j, a j ≤ Fintype.card β)
    (total : ∑ j, a j = Fintype.card α * Fintype.card β)
    (hm : 0 < Fintype.card β) (clean : Clean P) (sm : Smooth P)

theorem disk_quotient (S : Sections P) (L : Row α β) (y : Total P) (D : Disk y (index y)) :
    ∀ᶠ t in 𝓝 (0:ℂ), quotient S L (D.Y t) =
      pl L (D.data.G t).toLinearMap / pl S.ρ (D.data.G t).toLinearMap := by
  filter_upwards [D.data.ran] with t h
  exact quotient_eq S L _ _ (D.data.inj t) h

theorem Model.analytic (M : Model P C) (S : Sections P) (L : Row α β)
    (y : Total P) (hy : y ∉ cut P S.T) : AnalyticAt ℂ (quotient S L ∘ C.s y) 0 := by
  obtain ⟨D,u,he⟩ := M.disks y
  have nz := pl_miss S (D.Y 0) _ (D.data.inj 0) D.data.ran.self_of_nhds (by rwa [D.atZero])
  have a : AnalyticAt ℂ (quotient S L ∘ D.Y) 0 :=
    ((pl_analytic L D.data.ag).fun_div (pl_analytic S.ρ D.data.ag) nz).congr
      ((disk_quotient S L y D).mono fun _ h => h.symm)
  rw [he]
  exact a.comp_of_eq u.an u.zero

include pos cap total hm clean sm in
theorem pole (M : Model P C) (S : Sections P) (L : Row α β)
    (y : Total P) (hy : y ∈ cut P S.T) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧
      ∀ᶠ t in 𝓝[≠] (0:ℂ), quotient S L (C.s y t) = f t / t := by
  obtain ⟨D,u,he⟩ := M.disks y
  obtain ⟨ψ⟩ := wedge P
  obtain ⟨e⟩ := orientation P pos cap total
  obtain ⟨N⟩ := D.data.lift_marks clean
  have live := (N.det_order clean sm ψ e (by unfold index; split <;> simp)
    D.g D.affine D.param).1
  have ord := (N.pl_orders clean cap hm (tot pos total i) live S).2
  rw [D.atZero,ite_eq_left hy] at ord
  obtain ⟨v,av,nv,hv⟩ := ord
  have a := (pl_analytic L D.data.ag).comp_of_eq u.an u.zero
  have b := av.comp_of_eq u.an u.zero
  have nb : v (u.g 0) ≠ 0 := by rwa [u.zero]
  have nc : dslope u.g 0 0 ≠ 0 := by rw [dslope_same]; exact u.ne
  refine ⟨fun t => pl L (D.data.G (u.g t)).toLinearMap / (v (u.g t)*dslope u.g 0 t),
    a.fun_div (b.fun_mul (u.an.dslope 0)) (mul_ne_zero nb nc),?_⟩
  filter_upwards [(u.near.eventually (disk_quotient S L y D)).filter_mono nhdsWithin_le_nhds,
    (u.near.eventually hv).filter_mono nhdsWithin_le_nhds] with t ht h
  rw [he,Function.comp_apply,ht]
  have eg : u.g t = t * dslope u.g 0 t := by
    simpa only [u.zero,sub_zero,smul_eq_mul] using (sub_smul_dslope u.g 0 t).symm
  rw [show pl S.ρ (D.data.G (u.g t)).toLinearMap = u.g t * v (u.g t) from
    by simpa only [pl,pow_one] using h]
  rw [show u.g t * v (u.g t) = v (u.g t) * dslope u.g 0 t * t by
    nth_rw 1 [eg]; ring]
  ring

include pos cap total hm clean sm in
theorem model_ample (M : Model P C) (S : Sections P)
    (avoid : ∀ y ∈ cut P S.T, C.p y ≠ ∞) : C.Ample := by
  apply C.ample _ S.finite avoid
  intro j k ne
  let y := (C.inf j).val
  let z := (C.inf k).val
  have miss : y ∉ cut P S.T := fun h => avoid y h (C.inf j).property
  obtain ⟨D,_,_⟩ := M.disks y
  obtain ⟨D',_,_⟩ := M.disks z
  let G := (D.data.G 0).toLinearMap
  let F := (D'.data.G 0).toLinearMap
  have ry : LinearMap.range G = plane y := D.data.ran.self_of_nhds.trans (congrArg plane D.atZero)
  have rz : LinearMap.range F = plane z := D'.data.ran.self_of_nhds.trans (congrArg plane D'.atZero)
  have diff : LinearMap.range G ≠ LinearMap.range F := by
    rw [ry,rz]
    intro h
    have e : relax P y = relax P z := Subtype.ext h
    exact ne (C.inf.injective (Subtype.ext (clean.bijective.1 e)))
  obtain ⟨L,nl,zl⟩ := separating_row G F (D.data.inj 0) (D'.data.inj 0) diff
  have ny : quotient S L y ≠ 0 := by
    rw [quotient_eq S L y G (D.data.inj 0) ry]
    exact div_ne_zero nl (pl_miss S y G (D.data.inj 0) ry miss)
  have nz : quotient S L z = 0 := by
    rw [quotient_eq S L z F (D'.data.inj 0) rz,zl,zero_div]
  refine ⟨fun x => quotient S L x / quotient S L y,div_self ny,by change quotient S L z / _ = 0; rw [nz,zero_div],?_,?_⟩
  · intro x hx
    exact (M.analytic S L x hx).fun_div analyticAt_const ny
  intro x hx
  obtain ⟨u,au,h⟩ := pole pos cap total hm clean sm M S L x hx
  refine ⟨fun t => u t / quotient S L y,au.fun_div analyticAt_const ny,?_⟩
  filter_upwards [h] with t ht
  rw [ht,div_right_comm]

end Schubert.BHol
