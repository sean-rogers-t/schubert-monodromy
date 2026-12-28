module

public import ThreeGlobal.ExchangeLRGrouped
import Mathlib.Data.List.Sort

/-! A signed multiset of shifts for each half of a grouped product. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Signed.MITM

abbrev Event := ℕ × ℤ
abbrev Group := ℕ × ℕ

def weight (es : List Event) (f : ℕ → ℤ) : ℤ :=
  (es.map fun e => e.2 * f e.1).sum

@[simp] theorem weight_nil (f : ℕ → ℤ) : weight [] f = 0 := rfl
theorem weight_cons (e : Event) (es : List Event) (f : ℕ → ℤ) :
    weight (e::es) f = e.2 * f e.1 + weight es f := by simp [weight]

theorem weight_perm {es fs : List Event} (p : es.Perm fs) (f : ℕ → ℤ) :
    weight es f = weight fs f := (p.map _).sum_eq

theorem weight_congr {es : List Event} {f g : ℕ → ℤ}
    (h : ∀ e ∈ es, f e.1 = g e.1) : weight es f = weight es g := by
  unfold weight
  exact congrArg List.sum (List.map_congr_left fun e he => congrArg (e.2 * ·) (h e he))

def size (ps : List Group) : ℕ := (ps.map fun p => p.2+1).prod

def shift (a i n : ℕ) (e : Event) : Event :=
  (i * (a+1) + e.1, ((-1 : ℤ)^i * (n.choose i : ℤ)) * e.2)

/-- Expand each repeated step once per binomial choice. -/
def events : List Group → List Event
  | [] => [(0,1)]
  | p::ps =>
    let t := events ps
    (List.range (p.2+1)).flatMap fun i => t.map (shift p.1 i p.2)

private theorem length_blocks (a n k : ℕ) (t : List Event) :
    ((List.range k).flatMap fun i => t.map (shift a i n)).length = k * t.length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.flatMap_append,List.length_append,ih,Nat.succ_mul]
    simp

@[simp] theorem length_events (ps : List Group) : (events ps).length = size ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [events,length_blocks,ih]
    rfl

private theorem weight_shift (a i n : ℕ) (t : List Event) (f : ℕ → ℤ) :
    weight (t.map (shift a i n)) f =
      ((-1 : ℤ)^i * (n.choose i : ℤ)) * weight t (fun q => f (i * (a+1) + q)) := by
  induction t with
  | nil => simp
  | cons e t ih =>
    rw [List.map_cons,weight_cons,ih,weight_cons,mul_add ((-1 : ℤ)^i * (n.choose i : ℤ)),← mul_assoc ((-1 : ℤ)^i * (n.choose i : ℤ))]
    rfl

private theorem weight_blocks (a n k : ℕ) (t : List Event) (f : ℕ → ℤ) :
    weight ((List.range k).flatMap fun i => t.map (shift a i n)) f =
      ∑ i ∈ Finset.range k,
        ((-1 : ℤ)^i * (n.choose i : ℤ)) * weight t (fun q => f (i * (a+1) + q)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.flatMap_append,Finset.sum_range_succ,← ih,← weight_shift]
    simp [weight]

theorem expansion (ps : List Group) (f : ℤ → ℤ) (x : ℤ) :
    weight (events ps) (fun q => f (x-q)) = diff f (expand ps) x := by
  induction ps generalizing x with
  | nil => simp [events,weight,expand,diff]
  | cons p ps ih =>
    rw [events,weight_blocks,expand,List.flatMap_cons,← block_diff,block_eq]
    apply Finset.sum_congr rfl
    intro i _
    unfold summand
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one,← sub_sub,ih]
    rfl

def ordered (t : List Event) : List Event := t.mergeSort (fun a b => a.1 ≤ b.1)

theorem ordered_perm (t : List Event) : (ordered t).Perm t := List.mergeSort_perm ..

theorem sorted (t : List Event) : (ordered t).Pairwise (fun a b => a.1 ≤ b.1) := by
  simpa only [ordered,decide_eq_true_eq] using
    List.pairwise_mergeSort (le := fun a b : Event => a.1 ≤ b.1)
      (fun _ _ _ h g => by simp at *; omega) (fun a b => by simp; omega) t

end ThreePlane.Compute.LR.Signed.MITM
