module

public import Schubert.UnmarkedJacobianPlane

@[expose] public section

/-!
# Higher corank kills the first derivative of a determinant

Work over the dual numbers. Two independent reduced kernel vectors
force the determinant to vanish, even if neither vector lifts to a
primitive kernel vector. The proof applies the rank-one determinant
lemma and Cramer's identity without division.
-/

noncomputable section
namespace Schubert.FirstOrder
open Global Descent Witness DualNumber Module

section Ring

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [Module.Free R V] [Module.Finite R V]

theorem det_annihilator (F : V →ₗ[R] V) (c : R) (y : V)
    (g : V →ₗ[R] R) (gy : g y = 1) (ann : c • F y = 0) :
    c * LinearMap.det F = 0 := by
  classical
  let b := Module.Free.chooseBasis R V
  have eq := cramerVec_apply b F (c • y)
  rw [map_smul,ann] at eq
  have he := congrArg g eq.symm
  simpa [cramerVec,gy,mul_comm] using he

theorem two_columns (F : V →ₗ[R] V) (c : R) (x y u : V)
    (f g : V →ₗ[R] R) (fx : f x = 1) (fy : f y = 0) (gy : g y = 1)
    (hx : F x = c • u) (hy : c • F y = 0) :
    LinearMap.det F = 0 := by
  classical
  let A := F - f.smulRight (c • u)
  have ax : A x = 0 := by simp [A,hx,fx]
  have da : LinearMap.det A = 0 := singular_of_primitive A x f ax fx LinearMap.id
  have ay : (A + f.smulRight u) y = F y := by simp [A,fy]
  have ann := det_annihilator (A + f.smulRight u) c y g gy (by rw [ay,hy])
  let b := Module.Free.chooseBasis R V
  have same : A + f.smulRight (c • u) = F := sub_add_cancel _ _
  have eq := det_add_rankOne b A (c • u) f
  rw [same,da,zero_add] at eq
  rw [det_add_rankOne b,da,zero_add] at ann
  rw [eq]
  simpa only [cramerVec,map_smul,smul_eq_mul] using ann

end Ring

universe u
variable {K α β : Type u} [Field K] [Fintype α] [Fintype β]

omit [Fintype α] [Fintype β] in
theorem value_smul (t : K[ε]) (x : Space K[ε] α β) :
    value (t • x) = dual K t • value x := by
  apply Prod.ext <;> funext i <;> simp [value,mapAmbient,smul_eq_mul]

theorem corank_two (F : Op K[ε] α β) (P : Submodule K (Space K α β))
    (large : 1 < finrank K P) (hz : ∀ x ∈ P, (ε : K[ε]) • F (pureVec x) = 0) :
    LinearMap.det F = 0 := by
  obtain ⟨x,hx⟩ := finrank_pos_iff_exists_ne_zero.mp (lt_trans Nat.zero_lt_one large)
  have nx : x.val ≠ 0 := fun h => hx (Subtype.ext h)
  have out : ¬ P ≤ Submodule.span K {x.val} := by
    intro le
    exact large.not_ge ((Submodule.finrank_mono le).trans_eq (finrank_span_singleton nx))
  obtain ⟨y,hy,ny⟩ := Set.not_subset.mp out
  obtain ⟨f,hf⟩ := dual_line_through (pureVec x.val) nx
  let v := pureVec y - f (pureVec y) • pureVec x.val
  have nv : value v ≠ 0 := by
    unfold v; rw [map_sub,value_smul,value_pure,value_pure]
    exact fun he => ny (Submodule.mem_span_singleton.mpr ⟨_,(sub_eq_zero.mp he).symm⟩)
  obtain ⟨g,hg⟩ := dual_line_through v nv
  have hf0 : f v = 0 := by unfold v; rw [map_sub,map_smul,hf,smul_eq_mul,mul_one,sub_self]
  have seed := hz x.val x.property
  have hv : (ε : K[ε]) • F v = 0 := by
    unfold v; rw [map_sub,map_smul,smul_sub,hz y hy,smul_comm,seed,smul_zero,sub_zero]
  refine two_columns F ε _ v (pureVec (rate (F (pureVec x.val)))) f g hf hf0 hg ?_ hv
  apply ext
  · rw [value_eps]
    exact (eps_zero _).mp seed
  · rw [rate_eps,value_pure]

theorem determinant_large {m n : ℕ} {H : Plane K α β m} {P : Plane K α β n}
    (U : Lifts H) (W : Lifts P)
    (large : 1 < finrank K (H.toSubmodule ⊓ P.toSubmodule : Submodule K _)) :
    Determinantal U.val W.val := by
  intro A B hA hB
  apply corank_two (A+B) _ large
  intro x hx
  rw [← map_smul,LinearMap.add_apply]
  exact (congrArg₂ (· + ·) (LinearMap.mem_ker.mp (hA ((eps_mem U x).mpr hx.1)))
    (LinearMap.mem_ker.mp (hB ((eps_mem W x).mpr hx.2)))).trans (zero_add _)

end Schubert.FirstOrder
