module

public import ThreeGlobal.ExchangeSimplifyArray

/-!
# Projection along a line and the change in intersection ranks

Use the first ambient coordinate as pivot. The rank formulas apply to
arbitrary linear maps between the two ambient spaces.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Simplify

open ThreePlane.Frame Module Submodule

variable {K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}

/-- A quotient chart, with the first coordinate as pivot. -/
def project (v : Fin (n+1) → L) : (Fin (n+1) → L) →ₗ[L] (Fin n → L) where
  toFun w r := w r.succ - w 0 / v 0 * v r.succ
  map_add' w z := by
    funext r
    simp only [Pi.add_apply,add_div,add_mul]
    abel
  map_smul' t w := by
    funext r
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sub,mul_div_assoc,mul_assoc]

theorem project_onto (v : Fin (n+1) → L) : Function.Surjective (project v) := by
  intro w
  refine ⟨Fin.cons 0 w,?_⟩
  funext r
  simp [project]

theorem project_zero {v : Fin (n+1) → L} (hv : v 0 ≠ 0) : project v v = 0 := by
  funext r
  simp [project,div_self hv]

theorem project_fixed {v : Fin (n+1) → L} {τ : L ≃ₐ[K] L} (fix : ∀ j, τ (v j) = v j)
    (Q : Submodule L (Fin n → L)) :
    conjugatePlane τ (Q.comap (project v)) = (conjugatePlane τ Q).comap (project v) := by
  have h (i) : τ.symm (v i) = v i := τ.symm_apply_eq.mpr (fix i).symm
  ext w
  rw [mem_conjugatePlane,mem_comap,mem_comap,mem_conjugatePlane]
  simp only [project,LinearMap.coe_mk,AddHom.coe_mk,map_sub,map_mul,map_div₀,h]

theorem dim_map (p : (Fin (n+1) → L) →ₗ[L] (Fin n → L))
    (U : Submodule L (Fin (n+1) → L)) :
    finrank L (U.map p) + finrank L ↥(U ⊓ p.ker) = finrank L U := by
  have hk : LinearMap.ker (p.domRestrict U) = (U ⊓ p.ker).comap U.subtype := by
    ext x
    change p x.val = 0 ↔ x.val ∈ U ∧ p x.val = 0
    rw [and_iff_right x.property]
  have hh := (p.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,hk,(Submodule.comapSubtypeEquivOfLe
    (show U ⊓ p.ker ≤ U from inf_le_left)).finrank_eq] at hh
  exact hh

theorem dim_inf (p : (Fin (n+1) → L) →ₗ[L] (Fin n → L))
    (Q : Submodule L (Fin n → L)) (U : Submodule L (Fin (n+1) → L)) :
    finrank L ↥(Q.comap p ⊓ U) + finrank L (U.map p) =
      finrank L ↥(Q ⊓ U.map p) + finrank L U := by
  have d := dim_map p (U ⊓ Q.comap p)
  rw [← map_inf_eq_map_inf_comap,inf_assoc,inf_eq_right.mpr (LinearMap.ker_le_comap p)] at d
  rw [inf_comm (Q.comap p),inf_comm Q]
  have u := dim_map p U
  omega

end ThreePlane.Exchange.Simplify
