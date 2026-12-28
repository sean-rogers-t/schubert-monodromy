module

public import ThreeGlobal.ExchangeLRDPBoundBase

/-!
# Narrow score intervals

For an increasing source arm, summation by parts rewrites the Euler
contribution in terms of nonnegative source increments. These increments
sum to the terminal source rank. Thus the width of the resulting score
interval is at most the terminal source bound times the target bound,
independently of the number of vertices of the arm.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.DP

open ThreePlane.Profile

variable {ι : Type} {n k m s t : ℕ}

section Count

variable [DecidableEq ι] {f : Trans k m} {g : Trans s t}
    {menu : Menu ι n k m s t} {l : List ι} {lo hi : ℤ}

theorem compute_range (h : ∀ i ∈ l, ∀ a ∈ menu i, lo ≤ a.score ∧ a.score ≤ hi)
    {S : State ι n k m s t} (hs : S ∈ compute f g menu l) :
    l.length * lo ≤ S.score ∧ S.score ≤ l.length * hi := by
  induction l generalizing S with
  | nil =>
    obtain rfl := List.mem_singleton.mp hs
    simp [initial]
  | cons i l ih =>
    change S ∈ extend f g menu i (compute f g menu l) at hs
    obtain ⟨a,ha,q⟩ := List.mem_flatMap.mp (kept hs)
    obtain ⟨p,hp,q⟩ := List.mem_flatMap.mp q
    obtain ⟨u,_,q⟩ := List.mem_flatMap.mp q
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp q
    obtain ⟨left,right⟩ := List.forall_mem_cons.mp h
    have := left a ha
    have := ih right hp
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,insert]
    omega

theorem compute_span_le (f : Trans k m) (g : Trans s t)
    (h : ∀ i ∈ l, ∀ a ∈ menu i, lo ≤ a.score ∧ a.score ≤ hi)
    (ordered : lo ≤ hi) :
    (compute f g menu l).length ≤
      (l.length * (hi - lo).toNat + 1) * (k+m).choose k * (s+t).choose s := by
  let scores := Finset.Icc (l.length * lo) (l.length * hi)
  have card : scores.card = l.length * (hi - lo).toNat + 1 := by
    rw [Int.card_Icc]
    have cast : ((l.length * (hi - lo).toNat : ℕ) : ℤ) = l.length * hi - l.length * lo := by
      rw [Nat.cast_mul,Int.toNat_of_nonneg (sub_nonneg.mpr ordered),mul_sub]
    omega
  rw [← card]
  exact count_codes _ _ (compute_nodup ..) fun _ hs => Finset.mem_Icc.mpr (compute_range h hs)

end Count

/-- The first value and the subsequent increments are all nonnegative. -/
def Rising (u : Arm n) (U : ℤ) : Prop :=
  0 ≤ u 0 ∧ (∀ j : Fin n, u j.castSucc ≤ u j.succ) ∧ u (Fin.last n) ≤ U

theorem summation_by_parts (u v : Arm n) (c : ℤ) :
    armForm u v c =
      u 0 * v 0 + (∑ j : Fin n, (u j.succ - u j.castSucc) * v j.succ) -
        u (Fin.last n) * c := by
  rw [armForm,Fin.sum_univ_succ]
  simp only [sub_mul,Finset.sum_sub_distrib]
  ring

theorem increment_sum (u : Arm n) :
    u 0 + ∑ j : Fin n, (u j.succ - u j.castSucc) = u (Fin.last n) := by
  have e := Fin.sum_univ_succ u
  rw [Fin.sum_univ_castSucc] at e
  rw [Finset.sum_sub_distrib]
  omega

theorem armForm_range {u v : Arm n} {U V c : ℤ} (hu : Rising u U)
    (hv : ∀ j, 0 ≤ v j ∧ v j ≤ V) (hc : 0 ≤ c ∧ c ≤ V) :
    -(U * c) ≤ armForm u v c ∧ armForm u v c ≤ -(U * c) + U * V := by
  rw [summation_by_parts]
  have inc (j : Fin n) : 0 ≤ u j.succ - u j.castSucc := sub_nonneg.mpr (hu.2.1 j)
  have pos : 0 ≤ u 0 * v 0 + ∑ j : Fin n, (u j.succ - u j.castSucc) * v j.succ :=
    add_nonneg (mul_nonneg hu.1 (hv _).1)
      (Finset.sum_nonneg fun j _ => mul_nonneg (inc j) (hv _).1)
  have high : u 0 * v 0 + (∑ j : Fin n, (u j.succ - u j.castSucc) * v j.succ) ≤
      u (Fin.last n) * V := by
    have e := congrArg (· * V) (increment_sum u)
    rw [add_mul,Finset.sum_mul] at e
    exact (add_le_add (mul_le_mul_of_nonneg_left (hv _).2 hu.1)
      (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv _).2 (inc j))).trans_eq e
  have lower := mul_le_mul_of_nonneg_right hu.2.2 hc.1
  have upper := mul_le_mul_of_nonneg_right hu.2.2 (sub_nonneg.mpr hc.2)
  rw [mul_sub,mul_sub] at upper
  omega

theorem armForm_abs_le {u v : Arm n} {U V c : ℤ} (pos : 0 ≤ U) (hu : Rising u U)
    (hv : ∀ j, 0 ≤ v j ∧ v j ≤ V) (hc : 0 ≤ c ∧ c ≤ V) :
    (armForm u v c).natAbs ≤ (U * V).toNat := by
  have := armForm_range hu hv hc
  have := mul_nonneg pos hc.1
  have := mul_le_mul_of_nonneg_left hc.2 pos
  omega

end ThreePlane.Compute.LR.DP
