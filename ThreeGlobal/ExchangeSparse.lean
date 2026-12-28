module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Logic.Encodable.Pi

/-!
# Executable sparse polynomial arithmetic

A code need not have a normal form. The comparison checks the sum of coefficients
of each word up to permutation, on the union of the two finite supports.
The denotation and its surjectivity only occur in proofs.
-/

@[expose] public section
namespace ThreePlane.Compute

structure Ops (A : Type) where
  num : ℤ → A
  add : A → A → A
  mul : A → A → A
  eq : A → A → Bool

variable {A R σ : Type} [CommRing R]

structure Models (o : Ops A) (v : A → R) : Prop where
  onto : Function.Surjective v
  num : ∀ z, v (o.num z) = z
  add : ∀ a b, v (o.add a b) = v a + v b
  mul : ∀ a b, v (o.mul a b) = v a * v b
  eq : ∀ a b, o.eq a b = true ↔ v a = v b

def integers : Ops ℤ := ⟨id, (· + ·), (· * ·), (· == ·)⟩
theorem integers_model : Models integers (id : ℤ → ℤ) :=
  ⟨Function.surjective_id, fun _ => Int.cast_id.symm, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => beq_iff_eq⟩

abbrev Raw (σ A : Type) := List (List σ × A)

namespace Raw
open MvPolynomial

variable (o : Ops A)

def con (a : A) : Raw σ A := [([],a)]
def var (i : σ) : Raw σ A := [([i],o.num 1)]
def mul (p q : Raw σ A) : Raw σ A :=
  p.flatMap fun a => q.map fun b => (a.1 ++ b.1, o.mul a.2 b.2)

def collect [DecidableEq σ] (l : List σ) : Raw σ A → A
  | [] => o.num 0
  | (s,a) :: p => if l.Perm s then o.add a (collect l p) else collect l p

def equal [DecidableEq σ] (p q : Raw σ A) : Bool :=
  (p ++ q).all fun a => o.eq (collect o a.1 p) (collect o a.1 q)

def ops (σ : Type) [DecidableEq σ] : Ops (Raw σ A) :=
  ⟨fun z => con (o.num z), (· ++ ·), mul o, equal o⟩

noncomputable section

def expo : List σ → (σ →₀ ℕ)
  | [] => 0
  | i :: l => Finsupp.single i 1 + expo l

theorem expo_append (l t : List σ) : expo (l ++ t) = expo l + expo t := by
  induction l <;> simp_all [expo, add_assoc]

theorem expo_apply [DecidableEq σ] (l : List σ) (i : σ) : expo l i = l.count i := by
  induction l with
  | nil => simp [expo]
  | cons j l ih =>
    by_cases h : i = j
    · subst j; simp [expo, ih, Nat.add_comm]
    · simp [expo, ih, h, Ne.symm h]

theorem perm_iff (l t : List σ) : l.Perm t ↔ expo l = expo t := by
  classical
  rw [List.perm_iff_count, Finsupp.ext_iff]
  simp only [expo_apply]

variable (v : A → R)

def read : Raw σ A → MvPolynomial σ R
  | [] => 0
  | (s,a) :: p => monomial (expo s) (v a) + read p

@[simp] theorem read_con (a : A) : read (σ := σ) v (con a) = C (v a) := by
  simp [read, con, expo]

@[simp] theorem read_add (p q : Raw σ A) : read v (p ++ q) = read v p + read v q := by
  induction p with
  | nil => simp [read]
  | cons a p ih => simp only [List.cons_append, read, ih, add_assoc]

variable {v o} (M : Models o v)

include M in
theorem read_var (i : σ) : read v (var o i) = X i := by
  simp [read, var, expo, M.num, X]

include M in
theorem read_mul (p q : Raw σ A) : read v (mul o p q) = read v p * read v q := by
  induction p with
  | nil => simp [mul, read]
  | cons a p ih =>
    unfold mul at *
    rw [List.flatMap_cons, read_add, ih, read, add_mul]
    congr 1
    clear ih
    induction q with
    | nil => simp [read]
    | cons b q h =>
      rw [List.map_cons, read, h, read, mul_add, monomial_mul_monomial, expo_append, M.mul]

include M in
theorem read_onto : Function.Surjective (read (σ := σ) v) := by
  intro p
  induction p using induction_on with
  | C a =>
    obtain ⟨b,rfl⟩ := M.onto a
    exact ⟨con b, read_con _ _⟩
  | add p q hp hq =>
    obtain ⟨x,rfl⟩ := hp
    obtain ⟨y,rfl⟩ := hq
    exact ⟨x ++ y, read_add _ _ _⟩
  | mul_X p i hp =>
    obtain ⟨x,rfl⟩ := hp
    exact ⟨mul o x (var o i), by rw [read_mul M, read_var M]⟩

include M in
theorem read_collect [DecidableEq σ] (l : List σ) (p : Raw σ A) :
    v (collect o l p) = (read v p).coeff (expo l) := by
  induction p with
  | nil => simp [collect, M.num, read]
  | cons a p ih =>
    rw [collect, read, AddMonoidAlgebra.coeff_add, add_apply, MvPolynomial.coeff_monomial]
    split
    next h => rw [M.add, ih, ite_eq_left ((perm_iff ..).mp h)]
    next h => rw [ih, ite_eq_right (mt (perm_iff ..).mpr h), zero_add]

theorem missing (p : Raw σ A) (d : σ →₀ ℕ) (h : ∀ a ∈ p, d ≠ expo a.1) :
    (read v p).coeff d = 0 := by
  classical
  induction p with
  | nil => simp [read]
  | cons a p ih =>
    rw [read, AddMonoidAlgebra.coeff_add, add_apply, MvPolynomial.coeff_monomial, ite_eq_right (h a List.mem_cons_self), zero_add]
    exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)

include M in
theorem model [DecidableEq σ] : Models (ops o σ) (read v) := by
  refine ⟨read_onto M, fun z => ?_, read_add v, read_mul M, fun p q => ?_⟩
  · change read v (con (o.num z)) = _
    rw [read_con, M.num, map_intCast]
  · change equal o p q = true ↔ _
    simp only [equal, List.all_eq_true, M.eq, read_collect M]
    refine ⟨fun h => MvPolynomial.ext _ _ fun d => ?_, fun h a _ => by rw [h]⟩
    by_cases he : ∃ a ∈ p ++ q, d = expo a.1
    · obtain ⟨a,ha,rfl⟩ := he
      exact h a ha
    · rw [missing p d (fun a ha hd => he ⟨a,List.mem_append_left _ ha,hd⟩),
          missing q d (fun a ha hd => he ⟨a,List.mem_append_right _ ha,hd⟩)]

end
end Raw
end ThreePlane.Compute
