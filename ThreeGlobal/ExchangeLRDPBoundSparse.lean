module

public import ThreeGlobal.ExchangeLRDPBoundTrials

/-!
# Arms with a bounded number of rises

If a nonnegative path ending at `z` may change at no more than `t`
positions, the list contains at most `(z+t).choose t` entries. At a
forced flat step there is at most one predecessor. At any other step
summing the preceding bounds uses the hockey-stick identity.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.DP

namespace Sparse

open Choices

/-- At equal potentials no positive rise is allowed. -/
structure Step (b : Choices.Rule) (u v : ℤ) : Prop where
  nonneg : 0 ≤ b.lo
  inc : u ≤ v
  flat : u = v → b.rise ≤ 0

inductive Chain : List Choices.Rule → ℤ → Prop where
  | nil : Chain [] 0
  | cons {b : Choices.Rule} {bs : List Choices.Rule} {u v : ℤ} :
    Step b u v → Chain bs u → Chain (b :: bs) v

variable {b : Choices.Rule} {bs : List Choices.Rule} {u v z : ℤ}

theorem Step.tighten (h : Step b u v) (tail : List Choices.Rule) :
    Step (Choices.tighten b tail) u v := by
  cases tail with
  | nil => exact h
  | cons c _ => exact ⟨le_max_of_le_left h.nonneg,h.inc,h.flat⟩

theorem Chain.forward (h : Chain bs v) : Chain (Choices.forward bs) v := by
  induction h with
  | nil => exact .nil
  | cons e _ ih => exact .cons (e.tighten _) ih

theorem Chain.nonneg (h : Chain bs v) : 0 ≤ v := by
  induction h with
  | nil => exact le_rfl
  | cons e _ ih => exact ih.trans e.inc

theorem monotone (z : ℕ) {s t : ℕ} (h : s ≤ t) :
    (z+s).choose s ≤ (z+t).choose t := by
  rw [← Nat.choose_symm_add,← Nat.choose_symm_add (a := z) (b := t)]
  exact Nat.choose_le_choose z (Nat.add_le_add_left h _)

theorem Step.count (h : Step b u v) (hu : 0 ≤ u) (hz : 0 ≤ z)
    (f : ℤ → ℕ) (hf : ∀ x : ℤ, 0 ≤ x → f x ≤ (x.toNat + u.toNat).choose u.toNat) :
    ((interval (b.bounds z)).map f).sum ≤ (z.toNat + v.toNat).choose v.toNat := by
  have bounds (x : ℤ) (hx : x ∈ (interval (b.bounds z)).toFinset) :
      0 ≤ x ∧ x ≤ z ∧ z ≤ x + b.rise := by
    have g := (Choices.Rule.allows_iff b x z).mp
      ⟨hz,(mem_interval _ _).mp (List.mem_toFinset.mp hx)⟩
    exact ⟨h.nonneg.trans g.2.1,g.2.2.2⟩
  rw [← List.sum_toFinset f (Bands.interval_nodup _)]
  rcases h.inc.eq_or_lt with eq | lt
  · subst v
    have sub : (interval (b.bounds z)).toFinset ⊆ ({z} : Finset ℤ) := by
      intro x hx
      have := bounds x hx
      have := h.flat rfl
      exact Finset.mem_singleton.mpr (by omega)
    apply (Finset.sum_le_sum_of_subset sub).trans
    rw [Finset.sum_singleton]
    exact hf z hz
  apply le_trans _ (monotone z.toNat (show u.toNat+1 ≤ v.toNat by omega))
  rw [← Nat.add_assoc,← Nat.sum_range_add_choose]
  apply Finset.sum_le_sum_of_injOn Int.toNat
  · intro x hx y hy eq
    have := bounds _ hx
    have := bounds _ hy
    omega
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    have := bounds _ hx
    rw [Finset.mem_range]
    omega
  · exact fun x hx => hf x (bounds _ hx).1
  exact fun _ _ _ => Nat.zero_le _

theorem Chain.paths_le (h : Chain bs v) (hz : 0 ≤ z) (acc : List ℤ) :
    (paths bs z acc).length ≤ (z.toNat + v.toNat).choose v.toNat := by
  induction h generalizing z acc with
  | nil => simp [paths]
  | @cons b bs u v e tail ih =>
    rw [paths,List.length_flatMap]
    exact e.count tail.nonneg hz _ (fun x hx => ih hx (x :: acc))

theorem Chain.ofFn {n : ℕ} (f : Fin (n+1) → Choices.Rule) (r : Arm n)
    (foot : r 0 = 0) (ok : ∀ j, Step (f j) (r j) (Choices.next r v j)) :
    Chain (List.ofFn f).reverse v := by
  induction n generalizing v with
  | zero =>
    have endpt := ok (Fin.last 0)
    rw [Choices.next_last,show Fin.last 0 = 0 by rfl,foot] at endpt
    simp only [List.ofFn_succ,List.ofFn_zero,List.reverse_singleton]
    exact .cons endpt .nil
  | succ n ih =>
    have endpt := ok (Fin.last (n+1))
    rw [Choices.next_last] at endpt
    rw [List.ofFn_succ',List.concat_eq_append,List.reverse_append]
    refine .cons endpt (ih _ (fun i => r i.castSucc) foot ?_)
    intro i
    have e := ok i.castSucc
    rw [Choices.next_cast] at e
    rw [Choices.next_prefix]
    exact e

theorem assignments_le {n : ℕ} (f : Fin (n+1) → Choices.Rule) (r : Arm n)
    (foot : r 0 = 0) (ok : ∀ j, Step (f j) (r j) (Choices.next r v j))
    (hz : 0 ≤ z) :
    (assignments f z).length ≤ (z.toNat + v.toNat).choose v.toNat := by
  rw [assignments,List.length_map]
  exact (Chain.ofFn f r foot ok).forward.paths_le hz _

end Sparse

end ThreePlane.Compute.LR.DP
