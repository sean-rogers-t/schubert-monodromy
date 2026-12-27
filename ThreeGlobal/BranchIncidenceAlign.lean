module

public import ThreeGlobal.BranchRankDivisor

/-!
# Aligning two families of linear maps of equal ranks

Choose bases independently at the vertices so a second morphism with
the prescribed ranks is carried to the first. No surjectivity or
injectivity of the morphism is required.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Branch.Incidence

open Module Matrix ThreePlane.Pair ThreePlane.Profile
open Obstruction Block

variable {E : Type} [Field E] {m d : ℕ}

theorem align_linear (f g : (Fin d → E) →ₗ[E] (Fin m → E))
    (rk : finrank E f.range = finrank E g.range) :
    ∃ (A : (Fin d → E) ≃ₗ[E] (Fin d → E)) (B : (Fin m → E) ≃ₗ[E] (Fin m → E)),
      B.toLinearMap.comp f = g.comp A.toLinearMap := by
  have e : finrank E f.ker = finrank E g.ker := by
    have hf := f.finrank_range_add_finrank_ker
    rw [rk,← g.finrank_range_add_finrank_ker] at hf
    exact Nat.add_left_cancel hf
  let u := LinearEquiv.ofFinrankEq _ _ e
  obtain ⟨A,ha⟩ := Submodule.exists_linearEquiv_restrict_eq u
  let G := g.comp A.toLinearMap
  have k : f.ker = G.ker := by
    ext x
    change x ∈ f.ker ↔ A x ∈ g.ker
    constructor
    · intro hx
      rw [← ha ⟨x,hx⟩]
      exact (u ⟨x,hx⟩).property
    intro hx
    obtain ⟨y,hy⟩ := u.surjective ⟨A x,hx⟩
    have eq : A y = A x := (ha y).symm.trans (congrArg Subtype.val hy)
    exact (A.injective eq) ▸ y.property
  let v := f.quotKerEquivRange.symm.trans
    ((Submodule.quotEquivOfEq _ _ k).trans G.quotKerEquivRange)
  obtain ⟨B,hb⟩ := Submodule.exists_linearEquiv_restrict_eq v
  refine ⟨A,B,LinearMap.ext fun x => ?_⟩
  have hh := hb (f.quotKerEquivRange (Submodule.Quotient.mk x))
  rw [show v = _ from rfl,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
    LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,LinearMap.quotKerEquivRange_apply_mk,
    LinearMap.quotKerEquivRange_apply_mk] at hh
  exact hh.symm

theorem unit_det (A : (Fin d → E) ≃ₗ[E] (Fin d → E)) :
    IsUnit A.toLinearMap.toMatrix'.det := by
  apply isUnit_of_dvd_one
  refine ⟨A.symm.toLinearMap.toMatrix'.det,?_⟩
  rw [← Matrix.det_mul,← LinearMap.toMatrix'_comp,A.comp_symm,LinearMap.toMatrix'_id,
    Matrix.det_one]

theorem align (M N : Matrix (Fin m) (Fin d) E) (rk : M.rank = N.rank) :
    ∃ (A : Matrix (Fin d) (Fin d) E) (B : Matrix (Fin m) (Fin m) E),
      IsUnit A.det ∧ IsUnit B.det ∧ B * M = N * A := by
  rw [← Matrix.finrank_range_mulVecLin,← Matrix.finrank_range_mulVecLin] at rk
  obtain ⟨A,B,e⟩ := align_linear _ _ rk
  have h := congrArg LinearMap.toMatrix' e
  rw [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_comp,Matrix.toMatrix'_mulVecLin,
    Matrix.toMatrix'_mulVecLin] at h
  exact ⟨_,_,unit_det A,unit_det B,h⟩

end ThreePlane.Exchange.Branch.Incidence
