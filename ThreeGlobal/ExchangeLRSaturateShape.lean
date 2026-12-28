module

public import ThreeGlobal.ExchangeLRSaturateRead
public import ThreeGlobal.ExchangeLRSaturateRanks

/-! The normalized ranks of every inhabited balanced packet give an ordinary partition problem. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Saturate

open Module Matrix ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

def centralDim (r : VectorZ ι n) : ℕ := (r none).toNat

def arm (r : VectorZ ι n) (i : ι) (t : Fin (n+1)) : ℕ := (back r i t).toNat

def ordinary (r : VectorZ ι n) (i : ι) : Fin (centralDim r) → ℕ :=
  read (n-centralDim r) (arm r i)

theorem arm_balance {h : Fin (n+1) → ℕ} (u : Walk h k) (size : n = k+m) :
    armForm (fun t => h t) (fun t => (t.val : ℤ) - h t) m =
      -∑ j : Fin k, (read m h j : ℤ) := by
  have hm (j : Fin k) : ((u.index j).val : ℤ) - h (u.index j) = m - (read m h j : ℤ) := by
    rw [u.at_index]
    have := u.box size j
    change (↑(hit h j) : ℤ) - ↑(j.val+1) = m - ↑(m+(j.val+1)-hit h j)
    omega
  have z : (fun t => (h t : ℤ)) = (fun t => (ThreePlane.Pair.count u.index t : ℤ)) :=
    funext fun t => congrArg Nat.cast (u.count_index t).symm
  rw [z,armForm_count]
  simp only [hm,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring

theorem center (P : Fiber ar r) : (centralDim r : ℤ) = r none ∧ centralDim r ≤ n := by
  have lo : 0 ≤ r none := ((rk_nonneg P.val).trans_eq P.property.2) none
  have hi : r none ≤ (n : ℤ) := (P.property.2.symm.le.trans
    ((rk_mono (show P.val ≤ ⊤ from le_top)).trans_eq rk_top)) none
  unfold centralDim
  omega

variable [Fintype ι] [CharZero K]

theorem walk (q : Problem K ar r) (P : Fiber ar r) (i : ι) :
    Walk (arm r i) (centralDim r) := by
  have e (j : Fin (n+1)) : arm r i j = finrank L (hull ar P.val (some (i,j))) := by
    change (close r (some (i,j))).toNat = _
    rw [← rank_hull q P,rk,Int.toNat_natCast]
  constructor
  · rw [e]
    have h := (hull ar P.val (some (i,0))).finrank_le
    rw [finrank_pi,Fintype.card_fin] at h
    exact Nat.eq_zero_of_le_zero h
  · exact congrArg Int.toNat (last r i)
  · apply Fin.monotone_iff_le_succ.mpr
    intro j
    rw [e,e]
    exact Int.ofNat_le.mp (increasing q.free (keep ar P.val) (i,some j))
  intro j
  rw [e,e]
  have t := residual ar P.val (i,some j)
  have aux (u v : ℕ) (e : (j.val : ℤ) - ↑u ≤ ↑j.succ.val - ↑v) : v ≤ u+1 := by
    simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one] at e
    omega
  exact aux _ _ t

theorem profile (q : Problem K ar r) (P : Fiber ar r) :
    close r = ranks (arm r) (centralDim r) := by
  funext v
  rcases v with _|⟨i,j⟩
  · exact (center P).1.symm
  have h := ((rk_nonneg _).trans_eq (rank_hull q P)) (some (i,j))
  exact (Int.toNat_of_nonneg h).symm

theorem shape (q : Problem K ar r) (P : Fiber ar r) :
    Shape (ordinary r) n (n-centralDim r) := by
  obtain ⟨ec,hc⟩ := center P
  have hn : n = centralDim r + (n-centralDim r) := by omega
  refine ⟨hn,fun i => (walk q P i).anti _,fun i j => ?_,?_⟩
  · have := ((walk q P i).box hn j).1
    unfold ordinary read
    omega
  have z := (close_problem q P).zero
  rw [profile q P,euler_arms] at z
  change (centralDim r : ℤ) * ((n : ℤ) - centralDim r) +
    ∑ i, armForm (fun t => arm r i t) (fun t => (t.val : ℤ) - arm r i t)
      ((n : ℤ) - centralDim r) = 0 at z
  rw [show (n : ℤ) - centralDim r = ↑(n-centralDim r) by omega] at z
  simp only [fun i => arm_balance (walk q P i) hn,Finset.sum_neg_distrib] at z
  have hh := eq_of_sub_eq_zero (show (centralDim r : ℤ) * ↑(n-centralDim r) -
      ∑ i, ∑ j : Fin (centralDim r), (ordinary r i j : ℤ) = 0 by
    rw [sub_eq_add_neg]
    exact z)
  exact_mod_cast hh.symm

theorem shape_rank (q : Problem K ar r) (P : Fiber ar r) :
    close r = ranks (heights (shape q P)) (centralDim r) := by
  rw [profile q P]
  have h : heights (shape q P) = arm r := by
    funext i t
    have u : mark (shape q P) i = (walk q P i).index :=
      funext fun j => Fin.ext ((walk q P i).equation (shape q P).size j)
    rw [heights,u,(walk q P i).count_index]
  rw [h]

end ThreePlane.Compute.LR.Saturate
