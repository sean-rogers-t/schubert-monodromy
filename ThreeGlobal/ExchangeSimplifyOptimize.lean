module

public import ThreeGlobal.ExchangeSimplifyBalance
public import Mathlib.Data.List.MinMax

/-!
# Maximizing the total length of marked rows

Each label spends the number of rows below its chosen row. For a fixed
height k+1 there are k+1 possible budgets and k+1 possible choices for
each new label. The vector of optima for a suffix is computed once and
used by every budget for the preceding label. The value includes a
maximizing tuple of row indices, ready to perform the actual deletion.
-/

@[expose] public section
namespace ThreePlane.Exchange.Simplify.Common

variable {k d : ℕ}

structure Choice (d k : ℕ) where
  value : ℕ
  indices : Fin d → Fin (k+1)

abbrev Table (d k : ℕ) := Vector (Option (Choice d k)) (k+1)

def cost (r : Fin d → Fin (k+1)) := ∑ i, (k - (r i).val)
def value (a : Fin d → Fin (k+1) → ℕ) (r : Fin d → Fin (k+1)) := ∑ i, a i (r i)

def spare (t j : Fin (k+1)) : Fin (k+1) := ⟨t.val - (k - j.val),by omega⟩

def Choice.prepend (c : Choice d k) (w : Fin (k+1) → ℕ) (j : Fin (k+1)) : Choice (d+1) k :=
  ⟨w j + c.value,Fin.cons j c.indices⟩

def choices (w : Fin (k+1) → ℕ) (prev : Table d k) (t : Fin (k+1)) : List (Choice (d+1) k) :=
  (List.finRange (k+1)).filterMap fun j =>
    if k - j.val ≤ t.val then
      prev[(spare t j).val].map (fun c => c.prepend w j)
    else none

def table (k : ℕ) : (d : ℕ) → (Fin d → Fin (k+1) → ℕ) → Table d k
  | 0, _ => Vector.ofFn fun t =>
    if t.val = 0 then some ⟨0,Fin.elim0⟩ else none
  | d+1, a =>
    let prev := table k d (fun i => a i.succ)
    Vector.ofFn fun t => (choices (a 0) prev t).argmax Choice.value

def maximize (a : Fin d → Fin (k+1) → ℕ) : Option (Choice d k) :=
  (table k d a)[k]

variable {w : Fin (k+1) → ℕ} {prev : Table d k} {t : Fin (k+1)}

theorem mem_choices {x : Choice (d+1) k} :
    x ∈ choices w prev t ↔ ∃ (j : Fin (k+1)) (c : Choice d k), k - j.val ≤ t.val ∧
      prev[(spare t j).val] = some c ∧ x = c.prepend w j := by
  simp only [choices,List.mem_filterMap,List.mem_finRange,true_and]
  constructor
  · rintro ⟨j,h⟩
    split at h
    next le =>
      obtain ⟨c,hc,eq⟩ := Option.map_eq_some_iff.mp h
      exact ⟨j,c,le,hc,eq.symm⟩
    contradiction
  rintro ⟨j,c,le,hc,rfl⟩
  exact ⟨j,by rw [ite_eq_left le,hc]; rfl⟩

theorem cost_cons (j : Fin (k+1)) (r : Fin d → Fin (k+1)) :
    cost (Fin.cons j r) = (k - j.val) + cost r := by
  rw [cost,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,cost]

theorem value_cons (a : Fin (d+1) → Fin (k+1) → ℕ) (j : Fin (k+1)) (r : Fin d → Fin (k+1)) :
    value a (Fin.cons j r) = a 0 j + value (fun i => a i.succ) r := by
  rw [value,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,value]

theorem table_sound (a : Fin d → Fin (k+1) → ℕ) (t : Fin (k+1)) {x : Choice d k}
    (h : (table k d a)[t.val] = some x) :
    cost x.indices = t.val ∧ x.value = value a x.indices := by
  induction d generalizing t with
  | zero =>
    rw [table,Vector.getElem_ofFn] at h
    split at h
    next e =>
      cases h
      change t.val = 0 at e
      simp [cost,value,e]
    contradiction
  | succ d ih =>
    rw [table,Vector.getElem_ofFn] at h
    have ix : x ∈ choices (a 0) (table k d (fun i => a i.succ)) t :=
      List.argmax_mem (f := Choice.value) h
    obtain ⟨j,c,le,hc,rfl⟩ := mem_choices.mp ix
    obtain ⟨pay,score⟩ := ih _ (spare t j) hc
    dsimp only [Choice.prepend]
    rw [cost_cons,value_cons,pay,score]
    dsimp only [spare]
    omega

theorem table_maximal (a : Fin d → Fin (k+1) → ℕ) (t : Fin (k+1))
    (r : Fin d → Fin (k+1)) (pay : cost r = t.val) :
    ∃ x, (table k d a)[t.val] = some x ∧ value a r ≤ x.value := by
  induction d generalizing t with
  | zero =>
    rw [table,Vector.getElem_ofFn]
    have z : t.val = 0 := pay.symm.trans (by simp [cost])
    exact ⟨⟨0,Fin.elim0⟩,ite_eq_left z,by simp [value]⟩
  | succ d ih =>
    let j := r 0
    let tail := fun i : Fin d => r i.succ
    have eq : r = Fin.cons j tail := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [eq,cost_cons] at pay
    have le : k - j.val ≤ t.val := by omega
    have rest : cost tail = (spare t j).val := by dsimp [spare]; omega
    obtain ⟨c,hc,score⟩ := ih (fun i => a i.succ) (spare t j) tail rest
    let options := choices (a 0) (table k d (fun i => a i.succ)) t
    have hmem : c.prepend (a 0) j ∈ options := mem_choices.mpr ⟨j,c,le,hc,rfl⟩
    have ne : options.argmax Choice.value ≠ none := by
      rw [ne_eq,List.argmax_eq_none]
      exact List.ne_nil_of_mem hmem
    obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp ne
    rw [table,Vector.getElem_ofFn]
    refine ⟨x,hx,?_⟩
    rw [eq,value_cons]
    exact (Nat.add_le_add_left score _).trans
      (List.le_of_mem_argmax (f := Choice.value) hmem hx)

theorem maximize_sound {a : Fin d → Fin (k+1) → ℕ} {x : Choice d k}
    (h : maximize a = some x) :
    cost x.indices = k ∧ x.value = value a x.indices :=
  table_sound a (Fin.last k) h

theorem maximize_complete (a : Fin d → Fin (k+1) → ℕ) (r : Fin d → Fin (k+1))
    (pay : cost r = k) : ∃ x, maximize a = some x ∧ value a r ≤ x.value :=
  table_maximal a (Fin.last k) r pay

end ThreePlane.Exchange.Simplify.Common
