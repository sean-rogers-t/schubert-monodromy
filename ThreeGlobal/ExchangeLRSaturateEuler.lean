module

public import ThreeGlobal.ExchangeLRSaturate

/-! Saturating at a fixed center preserves Euler balance and forces a backward recurrence. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Saturate

open Module Matrix ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

variable {u v : Fin (n+1) → ℤ} {c : ℤ}

theorem forward (h : ∀ j : Fin n, u j.castSucc ≤ u j.succ)
    (a : 0 ≤ u 0) (b : 0 ≤ v) : 0 ≤ armForm u v 0 := by
  rw [armForm,Fin.sum_univ_succ,mul_zero,zero_add]
  apply sub_nonneg.mpr
  refine le_add_of_nonneg_of_le (mul_nonneg a (b _)) (Finset.sum_le_sum fun j _ => ?_)
  exact mul_le_mul_of_nonneg_right (h j) (b _)

theorem backward (a : 0 ≤ u) (h : ∀ j : Fin n, v j.castSucc ≤ v j.succ)
    (b : v (Fin.last n) ≤ c) :
    armForm u v c ≤ 0 ∧ (armForm u v c = 0 →
      ∀ j : Fin n, u j.castSucc = 0 ∨ v j.castSucc = v j.succ) := by
  have le (j : Fin n) (_ : j ∈ Finset.univ) :
      u j.castSucc * v j.castSucc ≤ u j.castSucc * v j.succ :=
    mul_le_mul_of_nonneg_left (h j) (a _)
  have p := Finset.sum_le_sum le
  have q := mul_le_mul_of_nonneg_left b (a (Fin.last n))
  rw [armForm,Fin.sum_univ_castSucc]
  refine ⟨by omega,fun e j => ?_⟩
  have eq := (Finset.sum_eq_sum_iff_of_le le).mp (by omega) j (Finset.mem_univ _)
  exact or_iff_not_imp_left.mpr fun ne => mul_left_cancel₀ ne eq

variable [Fintype ι]

theorem forward_sum (h : AlgebraicIndependent K (entries ar)) (p : preserved ar X)
    (le : X ≤ Y) (same : Y none = X none) : 0 ≤ euler (rk X) (rk Y - rk X) := by
  have eq : (rk Y - rk X) none = 0 := by
    exact sub_eq_zero.mpr (congrArg (fun U : Submodule L (Fin (armDim (none : ArmVertex ι n)) → L) =>
      (finrank L U : ℤ)) same)
  rw [euler_arms,eq,mul_zero,zero_add]
  refine Finset.sum_nonneg fun i _ => forward (fun j => increasing h p (i,some j))
    (rk_nonneg X _) (fun j => (sub_nonneg.mpr (rk_mono le)) _)

theorem hull_euler [CharZero K] (q : Problem K ar r) (P : Fiber ar r) :
    euler (rk (hull ar P.val)) (dims ι n - rk (hull ar P.val)) = 0 ∧
      ∀ i (j : Fin n), rk (hull ar P.val) (some (i,j.castSucc)) = r (some (i,j.castSucc)) ∨
        rk (hull ar P.val) (some (i,j.succ)) =
          rk (hull ar P.val) (some (i,j.castSucc))+1 := by
  let S := hull ar P.val
  let w := rk S
  let d := dims ι n - w
  have a := larger P.property.1
  have h := forward_sum q.free P.property.1 a rfl
  rw [P.property.2,sub_right] at h
  have ge : 0 ≤ euler w d := Exchange.nonneg q.free (keep ar P.val)
  have non (i : ι) := backward (u := fun j => (w-r) (some (i,j)))
    (v := fun j => d (some (i,j))) (c := d none)
    (fun _ => sub_nonneg.mpr ((P.property.2.symm.le.trans (rk_mono a)) _))
    (fun j => residual ar P.val (i,some j)) (residual ar P.val (i,none))
  have same : (w-r) none = 0 := sub_eq_zero.mpr (congrFun P.property.2 none)
  have e : euler (w-r) d =
      ∑ i, armForm (fun j => (w-r) (some (i,j))) (fun j => d (some (i,j))) (d none) := by
    rw [euler_arms,same,zero_mul,zero_add]
  rw [sub_left,show euler r d = euler r (dims ι n) - euler r w from sub_right ..] at e
  have le := Finset.sum_nonpos (s := Finset.univ) fun i _ => (non i).1
  have z := q.zero
  rw [sub_right] at z
  change 0 ≤ euler r w - euler r r at h
  refine ⟨show euler w d = 0 by omega,fun i j => ?_⟩
  have eq := (Finset.sum_eq_zero_iff_of_nonpos (s := Finset.univ) (fun i _ => (non i).1)).mp
    (by omega) i (Finset.mem_univ _)
  rcases (non i).2 eq j with h|h
  · exact .inl (sub_eq_zero.mp h)
  right
  change w (some (i,j.succ)) = w (some (i,j.castSucc)) + 1
  change (j.val : ℤ) - w (some (i,j.castSucc)) =
    (↑j.succ.val : ℤ) - w (some (i,j.succ)) at h
  simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one] at h
  omega

end ThreePlane.Compute.LR.Saturate
