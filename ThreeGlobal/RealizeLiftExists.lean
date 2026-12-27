module

public import ThreeGlobal.RealizeLiftClass

/-!
# Every shear lifts to the algebraic closure

No choice of compatible lifts for a group of transformations is needed.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open MvPolynomial IsFractionRing

variable {K U : Type} [Field K] [Infinite K] [Fintype U]
  {T : (U → K) →ₗ[K] (U → K)}

theorem polynomial_equiv (nil : ∀ x, T (T x) = 0) (t : K) :
    ∃ σ : MvPolynomial U K ≃+* MvPolynomial U K,
      ∀ P x, eval x (σ P) = eval (x+t • T x) P := by
  choose y h using fun (u : K) (P : MvPolynomial U K) =>
    polynomial_linear (LinearMap.id + u • T) P
  have eq (u : K) (P : MvPolynomial U K) (x : U → K) :
      eval x (y u P) = eval (x+u • T x) P := h u P x
  have inv (u : K) (P : MvPolynomial U K) : y u (y (-u) P) = P := by
    apply MvPolynomial.funext
    intro x
    rw [eq,eq,map_add,map_smul,nil,smul_zero,add_zero,neg_smul,add_neg_cancel_right]
  let σ : MvPolynomial U K ≃+* MvPolynomial U K :=
    { toFun := y t
      invFun := y (-t)
      left_inv := fun P => by simpa only [neg_neg] using inv (-t) P
      right_inv := inv t
      map_add' := fun P Q => MvPolynomial.funext (fun x => by
        rw [eq,map_add,map_add,eq,eq])
      map_mul' := fun P Q => MvPolynomial.funext (fun x => by
        rw [eq,map_mul,map_mul,eq,eq]) }
  exact ⟨σ,eq t⟩

theorem lift_exists (F L : Type) [Field F] [Field L] [Algebra F L]
    [Algebra (MvPolynomial U K) F] [IsFractionRing (MvPolynomial U K) F]
    [IsAlgClosure F L] (nil : ∀ x, T (T x) = 0) (t : K) :
    ∃ τ, Lift (genericMap (MvPolynomial U K) F L) T t τ := by
  obtain ⟨σ,hσ⟩ := polynomial_equiv nil t
  let a : F ≃+* F := ringEquivOfRingEquiv σ
  refine ⟨IsAlgClosure.equivOfEquiv L L a,fun P Q h => ?_⟩
  have eq : σ P = Q := MvPolynomial.funext fun x => (hσ P x).trans (h x).symm
  unfold genericMap
  rw [RingHom.comp_apply,RingHom.comp_apply,IsAlgClosure.equivOfEquiv_algebraMap]
  unfold a
  rw [ringEquivOfRingEquiv_algebraMap,eq]

end ThreePlane.Exchange.Realize
