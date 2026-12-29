import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

/-!
# Recurrence for powers of a finite sum of monomials

A word chooses one term from each factor. Its total weight is its
exponent vector. Signed coordinates allow targets outside the support.
The choice of a coordinate and a distinguished letter is arbitrary.
-/

namespace BlockRecurrence

variable {S R : Type} {B : ℕ}

def total (wt : S → R → ℤ) (w : Fin B → S) : R → ℤ :=
  fun r => ∑ i, wt (w i) r

variable [Fintype R] [Fintype S]

/-- Number of words of length B with exponent vector z, cast to ℤ. -/
def c (wt : S → R → ℤ) (B : ℕ) (z : R → ℤ) : ℤ :=
  ∑ w : Fin B → S, if total wt w = z then 1 else 0

theorem c_card (wt : S → R → ℤ) (B : ℕ) (z : R → ℤ) :
    c wt B z = ↑((Finset.univ.filter (fun w : Fin B → S => total wt w = z)).card) := by
  rw [c,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

/-- Symmetry of the chosen letter in a fixed word position. -/
private theorem position (wt : S → R → ℤ) (z : R → ℤ) (f : S → ℤ) (i : Fin (B+1)) :
    (∑ w : Fin (B+1) → S, f (w i) * (if total wt w = z then 1 else 0)) =
    ∑ w : Fin (B+1) → S, f (w 0) * (if total wt w = z then 1 else 0) := by
  let e := Equiv.swap (0 : Fin (B+1)) i
  let σ : Equiv.Perm (Fin (B+1) → S) :=
    ⟨fun w => w ∘ e, fun w => w ∘ e.symm, fun w => by funext j; simp,
      fun w => by funext j; simp⟩
  refine Fintype.sum_equiv σ _ _ (fun w => ?_)
  have h : total wt (σ w) = total wt w := by
    funext r
    exact Equiv.sum_comp e (fun j => wt (w j) r)
  have p : σ w 0 = w i := congrArg w (Equiv.swap_apply_left _ _)
  rw [h,p]

private theorem balance (wt : S → R → ℤ) (B : ℕ) (z : R → ℤ) (r : R) :
    (∑ w : Fin (B+1) → S, (z r - ((B : ℤ)+1) * wt (w 0) r) *
      (if total wt w = z then 1 else 0)) = 0 := by
  let f := fun x => z r - ((B : ℤ)+1) * wt x r
  let val := fun i => ∑ w : Fin (B+1) → S, f (w i) * (if total wt w = z then 1 else 0)
  have eq (i : Fin (B+1)) : val i = val 0 := position wt z f i
  have h : ∑ i, val i = 0 := by
    unfold val
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro w _
    rw [← Finset.sum_mul]
    split
    next hw =>
      have sub : ∑ j, wt (w j) r = z r := congrFun hw r
      simp only [f,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,sub]
      ring
    exact mul_zero _
  have t : ((B : ℤ)+1) * val 0 = 0 := by
    simpa only [eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_one] using h
  exact (mul_eq_zero.mp t).resolve_left (by omega)

omit [Fintype R] [Fintype S] in
private theorem cons_total (wt : S → R → ℤ) (s : S) (w : Fin B → S) :
    total wt (Fin.cons (α := fun _ => S) s w) = wt s + total wt w := by
  funext r
  simp only [total,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Pi.add_apply]

/-- General coefficient identity before isolating the distinguished term. -/
theorem moment (wt : S → R → ℤ) (B : ℕ) (z : R → ℤ) (r : R) :
    (∑ s, (z r - ((B : ℤ)+1) * wt s r) * c wt B (z - wt s)) = 0 := by
  have h := balance wt B z r
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (B+1) => S)),Fintype.sum_prod_type] at h
  apply Eq.trans _ h
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [c,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  have e : total wt w = z - wt s ↔ wt s + total wt w = z := by
    rw [eq_sub_iff_add_eq,add_comm]
  simp only [Fin.consEquiv_apply,Fin.cons_zero,cons_total,e]

variable [DecidableEq S]

/-- Solve for the coefficient at α by singling out one term of weight
two in coordinate r. No sign or size hypothesis on other coordinates is needed. -/
theorem recurrence (wt : S → R → ℤ) (B : ℕ) (α : R → ℤ) (r : R)
    (s₀ : S) (h : wt s₀ r = 2) :
    (2*(B : ℤ) - α r) * c wt B α =
      ∑ s ∈ Finset.univ.erase s₀, (α r + 2 - ((B : ℤ)+1)*wt s r) *
        c wt B (α + wt s₀ - wt s) := by
  have t := moment wt B (α + wt s₀) r
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)] at t
  simp only [Pi.add_apply,h,add_sub_cancel_right] at t
  exact Eq.trans (by ring) (neg_eq_of_add_eq_zero_right t)

/-- A target above the largest possible first coordinate is absent.
At the top coordinate only the constant word can contribute. -/
theorem boundary (wt : S → R → ℤ) (B : ℕ) (α : R → ℤ) (r : R)
    (s₀ : S) (h : wt s₀ r = 2) (smaller : ∀ s, s ≠ s₀ → wt s r < 2)
    (high : 2*(B : ℤ) ≤ α r) :
    c wt B α = if α = (fun j => (B : ℤ)*wt s₀ j) then 1 else 0 := by
  let w₀ : Fin B → S := fun _ => s₀
  have e : total wt w₀ = (fun j => (B : ℤ)*wt s₀ j) := by
    funext j
    simp [total,w₀]
  rw [c,Finset.sum_eq_single_of_mem w₀ (Finset.mem_univ _)]
  · rw [e]
    exact if_congr eq_comm rfl rfl
  intro w _ ne
  apply ite_eq_right
  intro bad
  have ub (i : Fin B) : wt (w i) r ≤ 2 := by
    by_cases eq : w i = s₀
    · rw [eq,h]
    exact (smaller _ eq).le
  have up : (∑ i, wt (w i) r) = ∑ _ : Fin B, (2 : ℤ) := by
    apply le_antisymm (Finset.sum_le_sum (fun i _ => ub i))
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]
    change 2*(B : ℤ) ≤ total wt w r
    rwa [bad]
  have each := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun i _ => ub i).mp up
  apply ne
  funext i
  by_contra e
  exact (smaller (w i) e).ne (each i (Finset.mem_univ _))

omit [Fintype S] [Fintype R] [DecidableEq S] in
/-- Every term needed below the boundary has smaller remaining depth.
The signed child coordinates may lie outside the support. -/
theorem progress (wt : S → R → ℤ) (B : ℕ) (α : R → ℤ) (r : R)
    (s₀ : S) (h : wt s₀ r = 2) (smaller : ∀ s, s ≠ s₀ → wt s r < 2)
    (low : α r < 2*(B : ℤ)) (s : S) (ne : s ≠ s₀) :
    (2*(B : ℤ) - (α + wt s₀ - wt s) r).toNat < (2*(B : ℤ) - α r).toNat := by
  rw [Pi.sub_apply,Pi.add_apply,h]
  have := smaller s ne
  omega

/-- Direct evaluation of the recurrence with a depth bound. All terms
are signed. The proof below shows that every division is exact at
sufficient depth. This reference evaluator does not cache subproblems. -/
def evaluate (wt : S → R → ℤ) (B : ℕ) (r : R) (s₀ : S) : ℕ → (R → ℤ) → ℤ
  | 0, α => if α = (fun j => (B : ℤ)*wt s₀ j) then 1 else 0
  | d+1, α =>
    if 2*(B : ℤ) ≤ α r then
      if α = (fun j => (B : ℤ)*wt s₀ j) then 1 else 0
    else
      (∑ s ∈ Finset.univ.erase s₀, (α r + 2 - ((B : ℤ)+1)*wt s r) *
        evaluate wt B r s₀ d (α + wt s₀ - wt s)) / (2*(B : ℤ)-α r)

theorem evaluate_eq (wt : S → R → ℤ) (B : ℕ) (r : R) (s₀ : S)
    (h : wt s₀ r = 2) (smaller : ∀ s, s ≠ s₀ → wt s r < 2)
    (d : ℕ) (α : R → ℤ) (enough : (2*(B : ℤ)-α r).toNat ≤ d) :
    evaluate wt B r s₀ d α = c wt B α := by
  induction d generalizing α with
  | zero =>
    rw [evaluate,boundary wt B α r s₀ h smaller (by omega)]
  | succ d ih =>
    rw [evaluate]
    split
    next hi => exact (boundary wt B α r s₀ h smaller hi).symm
    next low =>
      have e (s : S) (hs : s ∈ Finset.univ.erase s₀) :
          evaluate wt B r s₀ d (α + wt s₀ - wt s) = c wt B (α + wt s₀ - wt s) := by
        have lt := progress wt B α r s₀ h smaller (by omega) s (Finset.mem_erase.mp hs).1
        exact ih _ (by omega)
      have eq := Finset.sum_congr (s₁ := Finset.univ.erase s₀) rfl (fun s hs =>
        congrArg ((α r + 2 - ((B : ℤ)+1)*wt s r) * ·) (e s hs))
      rw [eq,← recurrence wt B α r s₀ h,Int.mul_ediv_cancel_left _ (by omega)]

namespace Quadratic

/-- One letter for each monomial of h₂ in n+1 variables. -/
abbrev Letter (n : ℕ) := {p : Fin (n+1) × Fin (n+1) // p.1 ≤ p.2}

def first (n : ℕ) : Letter n := ⟨(0,0),le_rfl⟩

def exponent {n : ℕ} (x : Letter n) (i : Fin (n+1)) : ℤ :=
  (if x.val.1 = i then 1 else 0) + (if x.val.2 = i then 1 else 0)

theorem head (n : ℕ) : exponent (first n) 0 = 2 := by
  simp [exponent,first]

theorem other {n : ℕ} (x : Letter n) (h : x ≠ first n) : exponent x 0 < 2 := by
  have no : ¬ (x.val.1 = 0 ∧ x.val.2 = 0) :=
    fun e => h (Subtype.ext (Prod.ext e.1 e.2))
  unfold exponent
  split <;> split <;> omega

/-- The coefficient of a prescribed monomial in h₂ raised to power B. -/
def coeff {n : ℕ} (B : ℕ) (α : Fin (n+1) → ℤ) := c exponent B α

theorem recurrence {n : ℕ} (B : ℕ) (α : Fin (n+1) → ℤ) :
    (2*(B : ℤ) - α 0) * coeff B α =
      ∑ x ∈ Finset.univ.erase (first n), (α 0 + 2 - ((B : ℤ)+1)*exponent x 0) *
        coeff B (α + exponent (first n) - exponent x) :=
  BlockRecurrence.recurrence exponent B α 0 (first n) (head n)

theorem boundary {n : ℕ} (B : ℕ) (α : Fin (n+1) → ℤ) (high : 2*(B : ℤ) ≤ α 0) :
    coeff B α = if α = (fun j => (B : ℤ)*exponent (first n) j) then 1 else 0 :=
  BlockRecurrence.boundary exponent B α 0 (first n) (head n) other high

theorem progress {n : ℕ} (B : ℕ) (α : Fin (n+1) → ℤ) (low : α 0 < 2*(B : ℤ))
    (x : Letter n) (hx : x ≠ first n) :
    (2*(B : ℤ) - (α + exponent (first n) - exponent x) 0).toNat <
      (2*(B : ℤ) - α 0).toNat :=
  BlockRecurrence.progress exponent B α 0 (first n) (head n) other low x hx

/-- Signed recurrence specialized to the complete quadratic symmetric function. -/
def run {n : ℕ} (B : ℕ) (α : Fin (n+1) → ℤ) :=
  evaluate exponent B 0 (first n) (2*(B : ℤ) - α 0).toNat α

theorem run_eq {n : ℕ} (B : ℕ) (α : Fin (n+1) → ℤ) : run B α = coeff B α :=
  evaluate_eq exponent B 0 (first n) (head n) other _ α le_rfl

end Quadratic

private def target (x y z : ℤ) : Fin (2+1) → ℤ := fun i =>
  if i.val = 0 then x else if i.val = 1 then y else z

#guard Quadratic.coeff 0 (target 0 0 0) == 1
#guard Quadratic.coeff 2 (target 2 1 1) == 4
#guard Quadratic.coeff 2 (target 4 0 0) == 1
#guard Quadratic.coeff 2 (target 4 (-1) 1) == 0
#guard Quadratic.coeff 2 (target 5 (-1) 0) == 0
#guard Quadratic.coeff 3 (target 2 2 2) == 21

#guard Quadratic.run 2 (target 2 1 1) == 4
#guard Quadratic.run 2 (target 4 (-1) 1) == 0
#guard Quadratic.run 3 (target 2 2 2) == 21


#print axioms c_card
#print axioms moment
#print axioms recurrence
#print axioms Quadratic.recurrence
#print axioms Quadratic.boundary
#print axioms Quadratic.progress
#print axioms Quadratic.run_eq

end BlockRecurrence
