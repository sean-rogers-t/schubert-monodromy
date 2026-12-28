module

public import ThreeGlobal.ExchangeLRPath
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Zero, one, and multiple two-row paths

At the first two weights `a,b`, choose the smallest possible contraction
`i = a + b - w` (truncated subtraction). When `i > 0` the fused weight equals
the new width, so every remaining weight fits. With four positive weights
and strict inequalities, `i + 1` works too.
-/

@[expose] public section
namespace ThreePlane.Compute.LR

theorem coeff_pos_iff (r : ℕ) (t : List ℕ) :
    0 < coeff r t ↔ ∃ w : ℕ, r + t.sum = 2*w ∧ r ≤ w ∧ ∀ x ∈ t, x ≤ w := by
  induction t generalizing r with
  | nil =>
    simp only [coeff_nil, List.sum_nil, add_zero, List.not_mem_nil, false_implies,
      implies_true, and_true]
    split
    · exact ⟨fun _ => ⟨0, by omega, by omega⟩, fun _ => by decide⟩
    · constructor
      · omega
      rintro ⟨w,hw,hr⟩
      omega
  | cons a t ih =>
    simp only [coeff_cons, Finset.sum_pos_iff, List.sum_cons, List.forall_mem_cons]
    constructor
    · rintro ⟨i,hi,h⟩
      rw [Finset.mem_range] at hi
      obtain ⟨v,e,b,ht⟩ := (ih _).mp h
      refine ⟨v+i, by omega, by omega, by omega, fun x hx => ?_⟩
      exact le_trans (ht x hx) (Nat.le_add_right _ _)
    rintro ⟨w,e,hr,ha,ht⟩
    let i := r + a - w
    refine ⟨i, Finset.mem_range.mpr (by dsimp [i]; omega), (ih _).mpr ?_⟩
    refine ⟨w-i, by dsimp [i]; omega, by dsimp [i]; omega, fun x hx => ?_⟩
    have h := ht x hx
    have g := List.le_sum_of_mem hx
    dsimp [i]
    omega

theorem count_pos_iff {t : List ℕ} {w : ℕ} (e : t.sum = 2*w) :
    0 < count t ↔ ∀ x ∈ t, x ≤ w := by
  rw [count, coeff_pos_iff]
  constructor
  · rintro ⟨v,h,_,ht⟩
    have eq : v = w := by omega
    exact eq ▸ ht
  exact fun h => ⟨w, by omega, Nat.zero_le w, h⟩

theorem count_zero_iff {t : List ℕ} {w : ℕ} (e : t.sum = 2*w) :
    count t = 0 ↔ ∃ x ∈ t, w < x := by
  rw [← not_iff_not, ← ne_eq, ← Nat.pos_iff_ne_zero, count_pos_iff e]
  simp

theorem coeff_sum (t : List ℕ) : coeff t.sum t = 1 := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    rw [List.sum_cons, coeff_cons, Finset.sum_eq_single a]
    · rwa [show a + t.sum + a - 2*a = t.sum by omega]
    · intro i hi ne
      rw [Finset.mem_range] at hi
      exact coeff_eq_zero_of_lt (by omega)
    intro h
    rw [Finset.mem_range] at h
    omega

theorem count_maximal {t : List ℕ} {w : ℕ} (e : t.sum = 2*w) (h : w ∈ t) :
    count t = 1 := by
  have p := List.perm_cons_erase h
  have g := p.sum_eq
  rw [List.sum_cons] at g
  rw [count_perm p, count_cons]
  exact (congrArg (fun r => coeff r (t.erase w)) (by omega : w = (t.erase w).sum)).trans
    (coeff_sum _)

@[simp] theorem count_pair (a b : ℕ) : count [a,b] = if a = b then 1 else 0 := by
  split
  · subst b
    rw [count_cons]
    simpa using coeff_sum [a]
  next h =>
    apply Nat.eq_zero_of_not_pos
    intro p
    obtain ⟨w,e,_,ha⟩ := (coeff_pos_iff 0 [a,b]).mp p
    have h₁ := ha a (by simp)
    have h₂ := ha b (by simp)
    simp only [List.sum_cons, List.sum_nil] at e
    omega

theorem count_triple_le (a b c : ℕ) : count [a,b,c] ≤ 1 := by
  rw [count_fusion]
  by_cases h : ∃ i ∈ Finset.range (min a b + 1), a + b - 2*i = c
  · obtain ⟨i,hi,e⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi, count_pair, ite_eq_left e]
    intro j hj hn
    rw [Finset.mem_range] at hi hj
    rw [count_pair, ite_eq_right (by omega)]
  have hzero : ∀ i ∈ Finset.range (min a b + 1), count [a + b - 2*i,c] = 0 := by
    intro i hi
    rw [count_pair, ite_eq_right (fun e => h ⟨i,hi,e⟩)]
  rw [Finset.sum_eq_zero hzero]
  exact Nat.zero_le _

theorem count_le_one_of_length_le {t : List ℕ} (h : t.length ≤ 3) : count t ≤ 1 := by
  match t with
  | [] => simp
  | [a] => rw [count_singleton]; split <;> decide
  | [a,b] => rw [count_pair]; split <;> decide
  | [a,b,c] => exact count_triple_le _ _ _
  | _ :: _ :: _ :: _ :: _ => simp at h; omega

theorem coeff_filter_pos (r : ℕ) (t : List ℕ) :
    coeff r (t.filter (0 < ·)) = coeff r t := by
  induction t generalizing r with
  | nil => rfl
  | cons a t ih =>
    by_cases h : 0 < a
    · rw [List.filter_cons_of_pos (by simpa using h), coeff_cons, coeff_cons]
      exact Finset.sum_congr rfl fun i _ => ih _
    have e : a = 0 := by omega
    subst a
    simp [coeff_cons, ih]

theorem count_filter_pos (t : List ℕ) : count (t.filter (0 < ·)) = count t :=
  coeff_filter_pos 0 t

theorem count_few {t : List ℕ} {w : ℕ} (e : t.sum = 2*w)
    (h : ∀ x ∈ t, x ≤ w) (l : (t.filter (0 < ·)).length ≤ 3) : count t = 1 := by
  have g := count_le_one_of_length_le l
  rw [count_filter_pos] at g
  have := (count_pos_iff e).mpr h
  omega

private theorem sum_filter_pos (t : List ℕ) : (t.filter (0 < ·)).sum = t.sum := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    cases a <;> simp [ih]

private theorem strict_tail {t : List ℕ} (h : 2 ≤ t.length) (p : ∀ x ∈ t, 0 < x) :
    ∀ x ∈ t, x < t.sum := by
  intro x hx
  have e := List.perm_cons_erase hx
  have l := e.length_eq
  rw [List.length_cons] at l
  have ne : t.erase x ≠ [] := by intro k; rw [k, List.length_nil] at l; omega
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ ne
  have b := List.le_sum_of_mem hy
  have a := p y (e.mem_iff.mpr (List.mem_cons_of_mem _ hy))
  have s := e.sum_eq
  rw [List.sum_cons] at s
  omega

private theorem count_many_pos {t : List ℕ} {w : ℕ} (e : t.sum = 2*w)
    (l : 4 ≤ t.length) (h : ∀ x ∈ t, 0 < x ∧ x < w) : 1 < count t := by
  obtain _ | ⟨a, _ | ⟨b,t⟩⟩ := t
  · simp at l
  · simp at l
  rw [List.sum_cons, List.sum_cons] at e
  rw [List.length_cons, List.length_cons] at l
  simp only [List.forall_mem_cons] at h
  obtain ⟨⟨pa,ha⟩,⟨pb,hb⟩,ht⟩ := h
  have g := strict_tail (t := t) (by omega) (fun x hx => (ht x hx).1)
  let i := a + b - w
  let f := fun j => count ((a + b - 2*j) :: t)
  have pos (j : ℕ) (lo : i ≤ j) (hi : j ≤ i + 1) : 0 < f j := by
    have hsum : ((a + b - 2*j) :: t).sum = 2*(w-j) := by
      rw [List.sum_cons]
      dsimp [i] at hi lo
      omega
    apply (count_pos_iff hsum).mpr
    rw [List.forall_mem_cons]
    dsimp [i] at hi lo
    refine ⟨by omega, fun x hx => ?_⟩
    have := (ht x hx).2
    have := g x hx
    omega
  have h₀ := pos i le_rfl (by omega)
  have h₁ := pos (i+1) (by omega) le_rfl
  have sub : {i,i+1} ⊆ Finset.range (min a b + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [Finset.mem_range]
    dsimp [i] at hj
    omega
  have lower := Finset.sum_le_sum_of_subset (f := f) sub
  rw [Finset.sum_insert (by simp), Finset.sum_singleton] at lower
  rw [count_fusion]
  exact lt_of_lt_of_le (by omega) lower

theorem count_many_iff {t : List ℕ} {w : ℕ} (e : t.sum = 2*w) :
    1 < count t ↔ 4 ≤ (t.filter (0 < ·)).length ∧ ∀ x ∈ t, x < w := by
  constructor
  · intro h
    have b := (count_pos_iff e).mp (by omega)
    constructor
    · by_contra! small
      have := count_few e b (by omega)
      omega
    intro x hx
    refine lt_of_le_of_ne (b x hx) ?_
    rintro rfl
    have := count_maximal e hx
    omega
  rintro ⟨many,strict⟩
  rw [← count_filter_pos]
  refine count_many_pos ((sum_filter_pos t).trans e) many ?_
  intro x hx
  obtain ⟨mem,p⟩ := List.mem_filter.mp hx
  exact ⟨of_decide_eq_true p, strict x mem⟩

theorem count_one_iff {t : List ℕ} {w : ℕ} (e : t.sum = 2*w) :
    count t = 1 ↔ (∀ x ∈ t, x ≤ w) ∧ ((t.filter (0 < ·)).length ≤ 3 ∨ w ∈ t) := by
  constructor
  · intro h
    have b := (count_pos_iff e).mp (by omega)
    refine ⟨b,?_⟩
    by_contra! fail
    have strict (x : ℕ) (hx : x ∈ t) : x < w :=
      lt_of_le_of_ne (b x hx) (fun v => fail.2 (v ▸ hx))
    have := (count_many_iff e).mpr ⟨by omega, strict⟩
    omega
  rintro ⟨b,small|mem⟩
  · exact count_few e b small
  exact count_maximal e mem

end ThreePlane.Compute.LR
