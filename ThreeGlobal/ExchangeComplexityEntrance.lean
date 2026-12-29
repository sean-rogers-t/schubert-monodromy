module

public import ThreeGlobal.ExchangeLRVolume

/-!
# An explicit family reaching the general-rank calculation

The labels are single boxes followed by equal rectangles of width two.
They survive trimming, both marked-row tests, the extension recognizer,
and the elementary solvers. The call trace consists of the original
job alone, with the original order on the labels.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Entrance

open ThreePlane.Exchange ThreePlane.Exchange.Algorithm.Extension
open ThreePlane.Duality Simplify.Common

variable {k m B : ℕ} {l : Partitions}

/-- Raw labels in execution order. -/
def raw (k m B : ℕ) : Partitions :=
  List.replicate (k*m - 2*B*(k-3)) [1] ++ List.replicate B (List.replicate (k-3) 2)

theorem label {u : List ℕ} (h : u ∈ raw k m B) :
    u = [1] ∨ u = List.replicate (k-3) 2 := by
  rcases List.mem_append.mp h with h|h
  · exact .inl (List.mem_replicate.mp h).2
  exact .inr (List.mem_replicate.mp h).2

theorem singles (hk : 5 ≤ k) (hm : k+2*B ≤ m) : k ≤ k*m - 2*B*(k-3) := by
  have := Nat.mul_le_mul_left (2*B) (Nat.sub_le k 3)
  have b := Nat.mul_le_mul_right k (show 1+2*B ≤ m by omega)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm m] at b
  omega

theorem valid (hk : 5 ≤ k) (hm : k+2*B ≤ m) : ValidInput k m (raw k m B) := by
  constructor
  · intro u hu
    rcases label hu with rfl|rfl
    · simp; omega
    simp [List.mem_replicate,List.pairwise_replicate]
    omega
  have le : 2*B*(k-3) ≤ k*m := by
    have := singles hk hm
    omega
  simp only [raw,List.map_append,List.map_replicate,List.sum_append,List.sum_replicate,
    List.sum_cons,List.sum_nil,nsmul_eq_mul,Nat.cast_id,Nat.add_zero,Nat.mul_one]
  rw [show B*((k-3)*2) = 2*B*(k-3) by ac_rfl,Nat.sub_add_cancel le]

theorem trimmed (k m B : ℕ) : (raw k m B).map trim = raw k m B := by
  simp only [raw,List.map_append,List.map_replicate,show trim [1] = [1] by rfl,
    trim_replicate (show 0 < 2 by decide)]

private theorem entry {u : List ℕ} (hu : u ∈ raw k m B) (v : ℕ) (hv : v ∈ u) : v ≤ 2 := by
  rcases label hu with rfl|rfl
  · simp at hv
    omega
  exact (List.mem_replicate.mp hv).2.le

private theorem width (hk : 5 ≤ k) (hm : k+2*B ≤ m)
    (i : Fin (raw k m B).length) (r : Fin k) : rows k (raw k m B) i r ≤ 2 :=
  let h := (raw k m B).get_mem i
  (rows_bound_iff i ((valid hk hm).1 _ h).1).mpr (entry h) r

private theorem dual_label (k m : ℕ) (l : Partitions) (j : Fin (Simplify.dual k m l).length) :
    ∃ i, rows m (Simplify.dual k m l) j = transpose m (rows k l i) := by
  obtain ⟨u,hu,e⟩ := List.mem_map.mp ((Simplify.dual k m l).get_mem j)
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
  refine ⟨i,funext fun r => ?_⟩
  rw [rows,← e,trim_row]
  simp

/-- A staircase strictly inside the short side rules out marked rows in
either orientation. After transposition the same staircase bounds each
score by the fraction `k/m` of its cost, with dimensions `(k+1,m+1)`. -/
theorem staircase_stop (v : ValidInput (k+1) (m+1) l) (le : k ≤ m) (pos : 0 < m)
    (bound : ∀ i r, rows (k+1) l i r ≤ k - r.val) :
    Simplify.step (k+1) (m+1) l = .stop := by
  apply (Simplify.step_stop ..).mpr
  constructor
  · intro r pay
    have h : value (rows (k+1) l) r ≤ cost r :=
      Finset.sum_le_sum fun i _ => bound i (r i)
    omega
  intro r pay
  have h : m * value (rows (m+1) (Simplify.dual (k+1) (m+1) l)) r ≤ k * cost r := by
    unfold value cost
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨t,eq⟩ := dual_label _ _ _ i
    rw [eq]
    have small : transpose (m+1) (rows (k+1) l t) (r i) ≤ k - (r i).val := by
      let j : Fin (k+1) := ⟨k - (r i).val,by omega⟩
      apply le_of_not_gt
      intro bad
      have gt := (lt_transpose_iff (((validInput_iff ..).mp v).2.rows t) j (r i)).mp bad
      have b := bound t j
      dsimp [j] at b gt
      omega
    apply (Nat.mul_le_mul_left m small).trans
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm m k]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_right _ le) _
  rw [pay,Nat.mul_comm k m] at h
  exact Nat.lt_succ_of_le (Nat.le_of_mul_le_mul_left h pos)

theorem step_stop (hk : 5 ≤ k) (hm : k+2*B ≤ m) :
    Simplify.step k m (raw k m B) = .stop := by
  cases k with
  | zero => omega
  | succ k =>
    cases m with
    | zero => omega
    | succ m =>
      apply staircase_stop (valid hk hm) (by omega) (by omega)
      intro i r
      have h := (raw (k+1) (m+1) B).get_mem i
      have len : ((raw (k+1) (m+1) B).get i).length ≤ k-1 := by
        rcases label h with e|e <;> rw [e] <;> simp <;> omega
      by_cases hr : ((raw (k+1) (m+1) B).get i).length ≤ r.val
      · simp only [rows,List.getElem?_eq_none hr,Option.getD_none,Nat.zero_le]
      have := width hk hm i r
      omega

theorem peel_none (hk : 5 ≤ k) (hm : k+2*B ≤ m) : peel k m (raw k m B) = none := by
  have b : (raw k m B).flatten.max?.getD 0 ≤ 2 := by
    cases e : (raw k m B).flatten.max? with
    | none => exact Nat.zero_le _
    | some x =>
      obtain ⟨p,hp,hx⟩ := List.mem_flatten.mp (List.max?_eq_some_iff.mp e).1
      exact entry hp x hx
  dsimp only [peel]
  split
  next h =>
    have eq := h.2.2.2.1
    simp only [guess] at eq
    omega
  rfl

theorem opposite_none (hk : 5 ≤ k) (hm : k+2*B ≤ m) :
    oppositeProbe k m (raw k m B) = none := by
  apply (oppositeProbe_none_iff ..).mpr
  refine ⟨valid hk hm,?_,?_⟩
  · intro i j _ r
    exact (Nat.add_le_add (width hk hm i r) (width hk hm j r.rev)).trans (by omega)
  have full : Opposite.support (rows k (raw k m B)) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    refine Opposite.mem_support.mpr ⟨⟨0,by omega⟩,?_⟩
    rcases label ((raw k m B).get_mem i) with e|e
    · rw [rows,e]
      simp
    rw [rows,e]
    simp [show 0 < k-3 by omega]
  rw [full,Finset.card_univ,Fintype.card_fin]
  have := singles hk hm
  simp only [raw,List.length_append,List.length_replicate]
  omega

theorem row_none (hk : 5 ≤ k) (hm : k+2*B ≤ m) :
    rowProbe k m (raw k m B) = none := by
  simp [rowProbe,pieriProbe,fourProbe,(validate_iff_validInput ..).mpr (valid hk hm),
    show k ≠ 1 by omega,show m ≠ 1 by omega,show k ≠ 2 by omega,show m ≠ 2 by omega]

theorem small_none (hk : 5 ≤ k) (hm : k+2*B ≤ m) :
    small k m (raw k m B) = none := by
  simp [small,(validate_iff_validInput ..).mpr (valid hk hm),show k ≠ 2 by omega,
    show m ≠ 2 by omega,row_none hk hm]

theorem probe_none (hk : 5 ≤ k) (hm : k+2*B ≤ m) (n : ℕ) :
    Simplify.probe n k m (raw k m B) = none := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [Simplify.probe,(validate_iff_validInput ..).mpr (valid hk hm),step_stop hk hm,
      trimmed,Simplify.detect,peel_none hk hm,opposite_none hk hm]

theorem terminal_eq (hk : 5 ≤ k) (hm : k+2*B ≤ m) :
    terminal k m (raw k m B) = Fast.fromPartitions k m (raw k m B) := by
  simp [terminal,small_none hk hm,opposite_none hk hm,orient,
    (validate_iff_validInput ..).mpr (valid hk hm),show ¬m < k by omega]

theorem main (hk : 5 ≤ k) (hm : k+2*B ≤ m) :
    Trace.main k m (raw k m B) =
      (Fast.fromPartitions k m (raw k m B),[⟨k,m,raw k m B⟩]) := by
  simp [Trace.main,small_none hk hm,trimmed,probe_none hk hm,Trace.wrap,
    show k ≠ 0 by omega,show m ≠ 0 by omega,peel_none hk hm,Trace.fallback,
    (validate_iff_validInput ..).mpr (valid hk hm),Trace.simplify,step_stop hk hm,
    Trace.record,terminal_eq hk hm]

theorem jobs (hk : 5 ≤ k) (hm : k+2*B ≤ m) :
    (Trace.main k m (raw k m B)).2 = [⟨k,m,raw k m B⟩] := by
  rw [main hk hm]

theorem shape (hk : 5 ≤ k) (hm : k+2*B ≤ m) :
    ThreePlane.Frame.Shape (rows k (raw k m B)) (k+m) m :=
  ((validInput_iff ..).mp (valid hk hm)).2

theorem candidates (hk : 5 ≤ k) (hm : k+2*B ≤ m) :
    Trace.candidates k m (raw k m B) = Fast.candidates (shape hk hm) (Equiv.refl _) := by
  simp [Trace.candidates,jobs hk hm,Trace.emitted,(validate_iff_validInput ..).mpr (valid hk hm),
    show k ≠ 2 by omega,show m ≠ 2 by omega,row_none hk hm,opposite_none hk hm,
    show ¬m < k by omega,Trace.emittedCore]
  split
  next h => rw [(validate_iff_validInput ..).mpr (valid hk hm)] at h; contradiction
  rfl

theorem pivot (hk : 5 ≤ k) (hm : k+2*B ≤ m) :
    Pivot.total k m (raw k m B) = Fast.Cost.charge (shape hk hm) (Equiv.refl _) := by
  simp [Pivot.total,Trace.charge,jobs hk hm,Trace.price,(validate_iff_validInput ..).mpr (valid hk hm),
    show k ≠ 2 by omega,show m ≠ 2 by omega,row_none hk hm,opposite_none hk hm,
    orientCharge,show ¬m < k by omega,dpCharge]
  split
  next h => rw [(validate_iff_validInput ..).mpr (valid hk hm)] at h; contradiction
  rfl

end ThreePlane.Compute.LR.Entrance
