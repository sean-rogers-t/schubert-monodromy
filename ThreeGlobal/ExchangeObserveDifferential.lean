module

public import ThreeGlobal.ExchangeObserveBase

/-!
# Testing the mixed equation along a line of arrow variations
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile Block CutField

variable {K L ι J T : Type} [Field K] [Field L] [Algebra K L]
  {n : ℕ} {a : ArmVertex ι n → ℕ} [Fintype J]

variable {e : J ≃ Block.Index a ⊕ T} {p : MvPolynomial J K} {σ : VectorZ ι n}
  {X : VertexMaps a a L} {I : Subspaces a L} {M Z : Family a L}

open Branch.Incidence MvPolynomial

/-- Differentiate in the tested block only. -/
def reading (e : J ≃ Block.Index a ⊕ T) (p : MvPolynomial J K)
    (M : Family a L) (y : T → L) : Family a L →ₗ[L] L where
  toFun W := gradient ((Sum.elim (values M) y) ∘ e) p
    ((Sum.elim (values W) 0) ∘ e)
  map_add' W W' := by
    rw [← map_add]
    congr 1
    funext i
    simp only [Function.comp_apply,Pi.add_apply]
    cases e i
    · rfl
    simp
  map_smul' c W := by
    rw [RingHom.id_apply,← map_smul]
    congr 1
    funext i
    simp only [Function.comp_apply,Pi.smul_apply]
    cases e i
    · rfl
    simp

private theorem chain_line (p : MvPolynomial J K) (z w : J → L) :
    ∃ f : Polynomial L, (∀ t : L, f.eval t = aeval (z+t • w) p) ∧
      (Polynomial.derivative f).eval 0 = gradient z p w := by
  classical
  change ∃ f : Polynomial L, _ ∧ _ = ∑ j, aeval z (pderiv j p) * w j
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨Polynomial.C (algebraMap K L c),fun _ => by rw [Polynomial.eval_C,aeval_C],?_⟩
    simp
  | add p q u v =>
    obtain ⟨f,hf,df⟩ := u
    obtain ⟨g,hg,dg⟩ := v
    refine ⟨f+g,fun _ => by rw [Polynomial.eval_add,hf,hg,map_add],?_⟩
    simp only [map_add,Polynomial.eval_add,df,dg,add_mul,Finset.sum_add_distrib]
  | mul_X p j u =>
    obtain ⟨f,hf,df⟩ := u
    have one : ∑ k, aeval z (pderiv k (X j : MvPolynomial J K)) * w k = w j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        rw [pderiv_X_of_ne (Ne.symm hk),map_zero,zero_mul]
      simp
    have expand : ∑ k, aeval z (pderiv k (p*X j)) * w k =
        (∑ k, aeval z (pderiv k p) * w k) * z j + aeval z p * w j := by
      simp only [pderiv_mul,map_add,map_mul,aeval_X,add_mul,Finset.sum_add_distrib]
      rw [← one,Finset.sum_mul,Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun _ _ => by ring
      exact Finset.sum_congr rfl fun _ _ => by ring
    refine ⟨f*(Polynomial.C (z j) + Polynomial.X * Polynomial.C (w j)),?_,?_⟩
    · intro t
      rw [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
        Polynomial.eval_C,Polynomial.eval_C,hf,map_mul,aeval_X]
      rfl
    rw [expand,Polynomial.derivative_mul,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_mul,df,hf]
    simp

variable {y : T → L}

theorem reading.line (e : J ≃ Block.Index a ⊕ T) (p : MvPolynomial J K)
    (M W : Family a L) (y : T → L) :
    ∃ f : Polynomial L, (∀ t : L, f.eval t = eval y (plug K e (values (M + t • W)) p)) ∧
      (Polynomial.derivative f).eval 0 = reading e p M y W := by
  let z := (Sum.elim (values M) y) ∘ e
  let w := (Sum.elim (values W) (0 : T → L)) ∘ e
  obtain ⟨f,hf,df⟩ := chain_line p z w
  refine ⟨f,fun t => ?_,df⟩
  rw [hf,eval_plug]
  congr 2
  funext i
  simp only [z,w,Pi.add_apply,Pi.smul_apply,Function.comp_apply]
  cases e i
  · rfl
  simp

theorem reading.vanish [Infinite L]
    (h : ∀ t : L, eval y (plug K e (values (M + t • Z)) p) = 0) :
    reading e p M y Z = 0 := by
  obtain ⟨f,hf,df⟩ := reading.line e p M Z y
  have eq : f = 0 := Polynomial.funext fun t => by rw [hf,h,Polynomial.eval_zero]
  rw [← df,eq,map_zero,Polynomial.eval_zero]

theorem reading.varies
    (h : ∃ i, aeval ((Sum.elim (values M) y) ∘ e) (pderiv (e.symm (.inl i)) p) ≠ 0) :
    ∃ W, reading e p M y W ≠ 0 := by
  classical
  obtain ⟨i,hi⟩ := h
  let W := blockAt (h := a) (Pi.single i (1 : L))
  have single : (Sum.elim (values W) (0 : T → L)) ∘ e = Pi.single (e.symm (.inl i)) 1 := by
    funext j
    by_cases he : j = e.symm (.inl i)
    · rw [he,Function.comp_apply,e.apply_symm_apply,Sum.elim_inl,Pi.single_eq_same]
      change (Pi.single i 1 : Block.Index a → L) i = 1
      simp
    rw [Pi.single_eq_of_ne he,Function.comp_apply]
    cases hj : e j with
    | inl k =>
      have hki : k ≠ i := fun eq => he (e.eq_symm_apply.mpr (eq ▸ hj))
      change (Pi.single i 1 : Block.Index a → L) k = 0
      exact Pi.single_eq_of_ne hki _
    | inr k => rfl
  refine ⟨W,?_⟩
  change gradient ((Sum.elim (values M) y) ∘ e) p ((Sum.elim (values W) (0 : T → L)) ∘ e) ≠ 0
  rw [single]
  simpa [gradient,Pi.single_apply] using hi

end ThreePlane.Exchange.Obstruction
