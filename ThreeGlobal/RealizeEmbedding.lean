module

public import ThreeGlobal.RealizeLiftExists

/-!
# Extending the shear formula to a generic tuple
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open MvPolynomial Submodule

variable {K L ι κ : Type} [Field K] [Field L] {d : ℕ}

def planeOver (b : K →+* L) (A : Submodule K (Vector K d)) : Submodule L (Vector L d) :=
  span L ((fun v => b ∘ v) '' (A : Set (Vector K d)))

def formOver (b : K →+* L) (φ : Vector K d →ₗ[K] K) : Vector L d →ₗ[L] L :=
  ∑ i, b (φ (Pi.single i 1)) • (LinearMap.proj i)

theorem formOver_apply (b : K →+* L) (φ : Vector K d →ₗ[K] K) (x : Vector L d) :
    formOver b φ x = ∑ i, b (φ (Pi.single i 1)) * x i := by
  rw [formOver,LinearMap.sum_apply]
  rfl

theorem form_eq (φ : Vector K d →ₗ[K] K) (x : Vector K d) :
    ∑ i, φ (Pi.single i 1) * x i = φ x := by
  have hx : ∑ i, x i • Pi.single i (1 : K) = x := by
    simpa only [← Pi.single_smul,smul_eq_mul,mul_one] using
      (show ∑ i, Pi.single i (x i) = x from Finset.univ_sum_single x)
  conv_rhs => rw [← hx,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

theorem formOver_comp (b : K →+* L) (φ : Vector K d →ₗ[K] K) (x : Vector K d) :
    formOver b φ (b ∘ x) = b (φ x) := by
  rw [formOver_apply,← form_eq φ x,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; rfl

theorem planeOver_ker (b : K →+* L) {φ : Vector K d →ₗ[K] K}
    {A : Submodule K (Vector K d)} (le : A ≤ φ.ker) : planeOver b A ≤ (formOver b φ).ker := by
  apply span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  change formOver b φ (b ∘ x) = 0
  rw [formOver_comp,LinearMap.mem_ker.mp (le hx),map_zero]

def constants (w : ParameterRing K ι κ d →+* L) := w.comp C

def entriesAt (w : ParameterRing K ι κ d →+* L) : Values L ι κ d := fun a => w (X a)

variable [DecidableEq ι] {w : ParameterRing K ι κ d →+* L}
  {τ : L ≃+* L} {t : K} {i : ι} {v : Vector K d} {φ : Vector K d →ₗ[K] K}

theorem Lift.const (h : Lift w (shear κ i v φ) t τ) (c : K) :
    τ (constants w c) = constants w c :=
  h (C c) (C c) (fun _ => by rw [eval_C,eval_C])

theorem Lift.entriesAt_eq (h : Lift w (shear κ i v φ) t τ) :
    τ ∘ entriesAt w = entriesAt w +
      constants w t • shear κ i (constants w ∘ v) (formOver (constants w) φ) (entriesAt w) := by
  funext ⟨k,j,r⟩
  let p : ParameterRing K ι κ d :=
    ∑ a, C (φ (Pi.single a 1)) * X (i,j,a)
  have eq (x : Values K ι κ d) : eval x p = φ (col x i j) := by
    unfold p
    simp only [map_sum,map_mul,eval_C,eval_X]
    exact form_eq φ (col x i j)
  have val : w p = formOver (constants w) φ (col (entriesAt w) i j) := by
    unfold p
    rw [map_sum,formOver_apply]
    exact Finset.sum_congr rfl fun a _ => by rw [map_mul]; rfl
  by_cases ki : k = i
  · subst k
    have hq := h (X (i,j,r)) (X (i,j,r) + C t * (p * C (v r))) (fun x => by
      rw [map_add,map_mul,map_mul,eval_C,eval_C,eval_X,eval_X,eq]
      simp [shear])
    rw [map_add,map_mul,map_mul,val] at hq
    simpa only [Function.comp_apply,entriesAt,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      shear,LinearMap.coe_mk,AddHom.coe_mk,ite_true,constants,RingHom.comp_apply] using hq
  have hq := h (X (k,j,r)) (X (k,j,r)) (fun _ => by
    rw [eval_X,eval_X]
    simp [shear,ki])
  simpa [entriesAt,shear,ki] using hq

end ThreePlane.Exchange.Realize
