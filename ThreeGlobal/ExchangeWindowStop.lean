module

public import ThreeGlobal.ExchangeTruncate
public import Mathlib.Data.Nat.Find

/-!
# Stop at the first window that determines every alphabet size

A reported size equal to L times the subset size may have been truncated.
Test successive windows starting at three, keeping the list returned at the
first unsaturated window. The trace is a proof, so the loop stores only its
current window and the oracle's current answer.
-/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

variable {p q : ℕ → List (ℕ × ℕ)} {xs : List (ℕ × ℕ)}

/-- No reported size equals its cap. -/
def uncapped (L : ℕ) (ys : List (ℕ × ℕ)) : Bool :=
  ys.all fun x => x.1 != L*x.2

theorem uncapped_iff (L : ℕ) (ys : List (ℕ × ℕ)) :
    uncapped L ys = true ↔ ∀ x ∈ ys, x.1 ≠ L*x.2 := by
  simp only [uncapped,List.all_eq_true,bne_iff_ne]

theorem uncapped_truncate_iff (valid : ∀ x ∈ xs, 1 ≤ x.2 ∧ 2*x.2 ≤ x.1) (L : ℕ) :
    uncapped L (truncate L xs) = true ↔ neededArity xs ≤ L := by
  rw [uncapped_iff,truncate,List.forall_mem_map,neededArity_le_iff valid]
  refine forall_congr' fun x => imp_congr_right fun _ => ?_
  change min x.1 (L*x.2) ≠ L*x.2 ↔ x.1 < L*x.2
  omega

theorem truncate_exact (valid : ∀ x ∈ xs, 1 ≤ x.2 ∧ 2*x.2 ≤ x.1) {L : ℕ}
    (le : neededArity xs ≤ L) : truncate L xs = xs := by
  have h := (neededArity_le_iff valid L).mp le
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨lt,rest⟩ := List.forall_mem_cons.mp h
    have tail := (List.forall_mem_cons.mp valid).2
    have eq := ih tail ((neededArity_le_iff tail L).mpr rest) rest
    change (min x.1 (L*x.2),x.2) :: truncate L xs = x :: xs
    rw [min_eq_left lt.le,eq]

/-- The two rules describe one call to the oracle at the current index.
Only a saturated answer requests a further call. -/
inductive WindowTrace (p : ℕ → List (ℕ × ℕ)) :
    ℕ → ℕ × List (ℕ × ℕ) → List ℕ → Prop where
  | stop {L} (done : uncapped L (p L) = true) : WindowTrace p L (L,p L) [L]
  | step {L r t} (more : uncapped L (p L) ≠ true) (next : WindowTrace p (L+1) r t) :
      WindowTrace p L r (L::t)

namespace Window

theorem advance (h : ∃ L, 3 ≤ L ∧ uncapped L (p L) = true) (L : ℕ)
    (le : L ≤ Nat.find h) (more : uncapped L (p L) ≠ true) : L < Nat.find h :=
  lt_of_le_of_ne le (fun eq => more (eq.symm ▸ (Nat.find_spec h).2))

/-- The least stopping index appears only in the termination proof. -/
def scan (p : ℕ → List (ℕ × ℕ)) (h : ∃ L, 3 ≤ L ∧ uncapped L (p L) = true)
    (L : ℕ) (le : L ≤ Nat.find h) : ℕ × List (ℕ × ℕ) :=
  let ys := p L
  if done : uncapped L ys then (L,ys)
  else scan p h (L+1) (advance h L le done)
termination_by Nat.find h - L
decreasing_by
  have := advance h L le done
  omega

private theorem scan_trace (p : ℕ → List (ℕ × ℕ)) (h : ∃ L, 3 ≤ L ∧ uncapped L (p L) = true)
    (L : ℕ) (le : L ≤ Nat.find h) : ∃ t, WindowTrace p L (scan p h L le) t := by
  rw [scan]
  dsimp only
  split
  next done => exact ⟨_,.stop done⟩
  next more =>
    obtain ⟨t,r⟩ := scan_trace p h (L+1) (advance h L le more)
    exact ⟨_,.step more r⟩
termination_by Nat.find h - L
decreasing_by
  have := advance h L le (by assumption)
  omega

end Window

/-- Return both the first unsaturated window and its answer. -/
def full (p : ℕ → List (ℕ × ℕ)) (h : ∃ L, 3 ≤ L ∧ uncapped L (p L) = true) :
    ℕ × List (ℕ × ℕ) :=
  Window.scan p h 3 (Nat.find_spec h).1

theorem WindowTrace.spec {L t r} (run : WindowTrace p L r t) :
    L ≤ r.1 ∧ r.2 = p r.1 ∧ uncapped r.1 (p r.1) = true ∧
      (∀ k, L ≤ k → k < r.1 → uncapped k (p k) ≠ true) ∧
      t = List.range' L (r.1+1-L) := by
  induction run with
  | @stop L done =>
    refine ⟨le_rfl,rfl,done,fun _ le lt => (not_lt_of_ge le lt).elim,?_⟩
    change [L] = List.range' L (L+1-L)
    rw [show L+1-L = 1 by omega,List.range'_succ]
    rfl
  | @step L r t more _ ih =>
    obtain ⟨le,eq,yes,past,trace⟩ := ih
    refine ⟨by omega,eq,yes,?_,?_⟩
    · intro k lo hi
      rcases lo.eq_or_lt with rfl|lt
      · exact more
      exact past k lt hi
    rw [show r.1+1-L = (r.1+1-(L+1))+1 by omega,List.range'_succ,trace]

/-- Exactly one call per index, from three through the returned window inclusive. -/
theorem full_trace (h : ∃ L, 3 ≤ L ∧ uncapped L (p L) = true) :
    WindowTrace p 3 (full p h) (List.range' 3 ((full p h).1 - 2)) := by
  obtain ⟨t,r⟩ := Window.scan_trace p h 3 (Nat.find_spec h).1
  change WindowTrace p 3 (full p h) t at r
  have eq := r.spec.2.2.2.2
  rw [show (full p h).1 - 2 = (full p h).1+1-3 by omega,← eq]
  exact r

theorem full_spec (h : ∃ L, 3 ≤ L ∧ uncapped L (p L) = true) :
    let r := full p h
    3 ≤ r.1 ∧ r.2 = p r.1 ∧ uncapped r.1 (p r.1) = true ∧
      ∀ k, 3 ≤ k → k < r.1 → uncapped k (p k) ≠ true := by
  obtain ⟨le,eq,yes,past,_⟩ := (full_trace h).spec
  exact ⟨le,eq,yes,past⟩

theorem full_of_first (h : ∃ L, 3 ≤ L ∧ uncapped L (p L) = true) {L : ℕ}
    (lo : 3 ≤ L) (yes : uncapped L (p L) = true)
    (past : ∀ k, 3 ≤ k → k < L → uncapped k (p k) ≠ true) :
    full p h = (L,p L) := by
  obtain ⟨le,eq,done,more⟩ := full_spec h
  have size := le_antisymm (le_of_not_gt (fun lt => more L lo lt yes))
    (le_of_not_gt (fun lt => past _ le lt done))
  exact Prod.ext size (eq.trans (congrArg p size))

/-- Replaying only the answers used in the original scan suffices. -/
theorem full_replay (hp : ∃ L, 3 ≤ L ∧ uncapped L (p L) = true)
    (hq : ∃ L, 3 ≤ L ∧ uncapped L (q L) = true)
    (same : ∀ L, 3 ≤ L → L ≤ (full p hp).1 → p L = q L) :
    full p hp = full q hq := by
  obtain ⟨lo,eq,yes,past⟩ := full_spec hp
  have last := same _ lo le_rfl
  rw [full_of_first hq lo (by rwa [← last]) (fun k le lt => by
    rw [← same k le lt.le]
    exact past k le lt)]
  exact Prod.ext rfl (eq.trans last)

variable (valid : ∀ x ∈ xs, 1 ≤ x.2 ∧ 2*x.2 ≤ x.1)

include valid in
theorem full_stops_on
    (ok : ∀ L, 3 ≤ L → L ≤ max 3 (neededArity xs) → p L = truncate L xs) :
    ∃ L, 3 ≤ L ∧ uncapped L (p L) = true := by
  refine ⟨_,le_max_left 3 (neededArity xs),?_⟩
  rw [ok _ (le_max_left ..) le_rfl,uncapped_truncate_iff valid]
  exact le_max_right ..

include valid in
theorem full_eq_on
    (ok : ∀ L, 3 ≤ L → L ≤ max 3 (neededArity xs) → p L = truncate L xs)
    (h : ∃ L, 3 ≤ L ∧ uncapped L (p L) = true) :
    full p h = (max 3 (neededArity xs),xs) := by
  let M := max 3 (neededArity xs)
  have lo : 3 ≤ M := le_max_left ..
  have le : neededArity xs ≤ M := le_max_right ..
  have stop : uncapped M (p M) = true := by
    rw [ok _ lo le_rfl,uncapped_truncate_iff valid]
    exact le
  have past (k) (hk : 3 ≤ k) (lt : k < M) : uncapped k (p k) ≠ true := by
    rw [ok _ hk lt.le,ne_eq,uncapped_truncate_iff valid]
    exact fun e => (not_le_of_gt lt) (max_le hk e)
  rw [full_of_first h lo stop past,ok _ lo le_rfl,truncate_exact valid le]

include valid in
theorem full_stops (ok : ∀ L, p L = truncate L xs) :
    ∃ L, 3 ≤ L ∧ uncapped L (p L) = true :=
  full_stops_on valid (fun L _ _ => ok L)

include valid in
theorem full_eq (ok : ∀ L, p L = truncate L xs)
    (h : ∃ L, 3 ≤ L ∧ uncapped L (p L) = true) :
    full p h = (max 3 (neededArity xs),xs) :=
  full_eq_on valid (fun L _ _ => ok L) h

end ThreePlane.Exchange.Wreath.Local
