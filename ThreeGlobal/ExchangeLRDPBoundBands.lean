module

public import ThreeGlobal.ExchangeLRDPBoundMeet

/-!
# Counting arm choices

Suppose an arm has a nondecreasing sequence of capacities starting
at zero. If each source is nonnegative and its rise to the next
vertex is bounded by the corresponding increase in capacity, the
number of paths reaching `z` is at most the binomial coefficient for
choosing `z` units from the final capacity. The bound counts generated
list entries, before either the validity test or compression.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.DP

open ThreePlane.Profile ThreePlane.Pair ThreePlane.Exchange.Algorithm

namespace Bands

open Choices

/-- One local rule can use at most the indicated increase in capacity. -/
structure Step (b : Choices.Rule) (u v : ℤ) : Prop where
  nonneg : 0 ≤ b.lo
  cap : b.hi ≤ u
  inc : u ≤ v
  rise : b.rise ≤ v-u

inductive Chain : List Choices.Rule → ℤ → Prop where
  | nil : Chain [] 0
  | cons {b : Choices.Rule} {bs : List Choices.Rule} {u v : ℤ} :
    Step b u v → Chain bs u → Chain (b :: bs) v

variable {b : Choices.Rule} {bs : List Choices.Rule} {u v z : ℤ}

theorem Step.tighten (h : Step b u v) (tail : List Choices.Rule) :
    Step (Choices.tighten b tail) u v := by
  cases tail with
  | nil => exact h
  | cons c _ => exact ⟨le_max_of_le_left h.nonneg,min_le_of_left_le h.cap,h.inc,h.rise⟩

theorem Chain.forward (h : Chain bs v) : Chain (Choices.forward bs) v := by
  induction h with
  | nil => exact .nil
  | cons e _ ih => exact .cons (e.tighten _) ih

theorem Chain.nonneg (h : Chain bs v) : 0 ≤ v := by
  induction h with
  | nil => exact le_rfl
  | cons e _ ih => exact ih.trans e.inc

theorem interval_nodup (d : Joint.Fast.Band) : (interval d).Nodup :=
  (List.nodup_range (n := _)).map (fun _ _ h => Int.ofNat_injective (add_left_cancel h))

theorem Step.count (h : Step b u v) (hu : 0 ≤ u) (hz : 0 ≤ z)
    (f : ℤ → ℕ) (hf : ∀ x, 0 ≤ x ∧ x ≤ u → f x ≤ u.toNat.choose x.toNat) :
    ((interval (b.bounds z)).map f).sum ≤ v.toNat.choose z.toNat := by
  have bounds (x : ℤ) (hx : x ∈ (interval (b.bounds z)).toFinset) :
      (0 ≤ x ∧ x ≤ u) ∧ x ≤ z ∧ z-x ≤ v-u := by
    have g := (Choices.Rule.allows_iff b x z).mp
      ⟨hz,(mem_interval _ _).mp (List.mem_toFinset.mp hx)⟩
    have := h.cap
    have := h.rise
    have := h.nonneg
    omega
  have add : u.toNat + (v-u).toNat = v.toNat := by have := h.inc; omega
  rw [← List.sum_toFinset f (interval_nodup _), ← add,Nat.add_choose_eq]
  let e := fun x : ℤ => (x.toNat,(z-x).toNat)
  apply Finset.sum_le_sum_of_injOn e
  · intro x hx y hy eq
    have a := (bounds _ hx).1
    have b := (bounds _ hy).1
    have c : x.toNat = y.toNat := congrArg Prod.fst eq
    omega
  · intro q hq
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
    have := bounds _ hx
    rw [Finset.mem_antidiagonal]
    dsimp only [e]
    omega
  · intro x hx
    have t := bounds x hx
    have one := Nat.choose_pos (show (z-x).toNat ≤ (v-u).toNat by omega)
    exact (hf x t.1).trans (Nat.le_mul_of_pos_right _ one)
  exact fun _ _ _ => Nat.zero_le _

theorem Chain.paths_le (h : Chain bs v) (hz : 0 ≤ z ∧ z ≤ v) (acc : List ℤ) :
    (paths bs z acc).length ≤ v.toNat.choose z.toNat := by
  induction h generalizing z acc with
  | nil => rw [show z = 0 by omega]; simp [paths]
  | @cons b bs u v e tail ih =>
    rw [paths,List.length_flatMap]
    exact e.count tail.nonneg hz.1 _ (fun x hx => ih hx (x :: acc))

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
    (hz : 0 ≤ z ∧ z ≤ v) :
    (assignments f z).length ≤ v.toNat.choose z.toNat := by
  rw [assignments,List.length_map]
  exact (Chain.ofFn f r foot ok).forward.paths_le hz _

end Bands

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Algorithm

theorem meet_choice_le {ι : Type} {n : ℕ} {r : VectorZ ι n} {z : ℤ}
    (inc : Inside.Increasing r) (i : ι) (foot : r (some (i,0)) = 0)
    (hz : 0 ≤ z ∧ z ≤ r none) :
    (Choices.meet r z i).length ≤ (r none).toNat.choose z.toNat := by
  have step (b : ArmArrow ι n) :
      Bands.Step (Choices.meetRule r b) (r (armSource b)) (r (armTarget b)) :=
    ⟨le_max_left _ _,le_rfl,inc b,le_rfl⟩
  refine Bands.assignments_le (fun j => Choices.meetRule r (Choices.arrow i j))
    (read r i) foot (fun j => ?_) hz
  cases j using Fin.lastCases with
  | last =>
    rw [Choices.next_last]
    simp only [Choices.arrow,Fin.lastCases_last]
    exact step (i,none)
  | cast j =>
    rw [Choices.next_cast]
    simp only [Choices.arrow,Fin.lastCases_castSucc]
    exact step (i,some j)

end ThreePlane.Compute.LR.DP
