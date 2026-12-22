module

public import Schubert.PresentationBasis

@[expose] public section

/-! # Rectangle complements and the transpose of the Pieri rule

Rotating a horizontal strip by 180 degrees reverses the inclusion of
its two complementary shapes. This is the combinatorial input to the
integral duality calculation.
-/

noncomputable section
namespace Schubert.Presentation
open Alternant Finset

variable {k m t : ℕ} {x y : Shape k m}

/-- Rotate the complement in the rectangle by half a turn. -/
def dualShape (x : Shape k m) : Shape k m :=
  ⟨fun j => m - x.val j.rev,
    fun _ _ h => Nat.sub_le_sub_left (x.property.1 (Fin.rev_le_rev.mpr h)) m,
    fun _ => Nat.sub_le _ _⟩

@[simp] theorem dualShape_dual (x : Shape k m) : dualShape (dualShape x) = x := by
  apply Subtype.ext
  funext j
  exact (congrArg (fun l => m - (m - x.val l)) (Fin.rev_rev j)).trans
    (Nat.sub_sub_self (x.property.2 j))

theorem dualShape_eq : dualShape x = y ↔ x = dualShape y := by
  constructor <;> intro h <;> simpa using (congrArg dualShape h)

theorem empty_class (k m : ℕ) :
    basisClass k m (dualShape (rectangle k m)) = 1 := by
  have he : (dualShape (rectangle k m)).val = 0 := funext fun _ => Nat.sub_self m
  rw [basisClass,he,schur_zero,map_one]

/-- The transition predicate for multiplication by σₜ. -/
def Adds (x y : Shape k m) (t : ℕ) : Prop :=
  ∃ d : Strip x.val t, x.val + d.val.val = y.val

theorem Adds.reverse (h : Adds x y t) : Adds (dualShape y) (dualShape x) t := by
  obtain ⟨d,hd⟩ := h
  have eq (j : Fin k) : x.val j + d.val.val j = y.val j := congrFun hd j
  have reverse (j : Fin k) :
      m - y.val j.rev + d.val.val j.rev = m - x.val j.rev := by
    have := y.property.2 j.rev
    have := eq j.rev
    omega
  have sum : ∑ j : Fin k, d.val.val j.rev = t :=
    (Equiv.sum_comp Fin.revPerm d.val.val).trans d.val.property
  have fit : Fits (dualShape y).val (fun j => d.val.val j.rev) := by
    intro j l hjl
    change m - y.val l.rev + d.val.val l.rev ≤ m - y.val j.rev
    rw [reverse]
    apply Nat.sub_le_sub_left
    rw [← eq]
    exact d.property _ _ (Fin.rev_lt_rev.mpr hjl)
  exact ⟨⟨⟨_,sum⟩,fit⟩,funext reverse⟩

theorem adds_dual : Adds x y t ↔ Adds (dualShape y) (dualShape x) t :=
  ⟨Adds.reverse, fun h => by simpa using h.reverse⟩

variable [NeZero k]
open scoped Classical

theorem atShape_weight (y : Shape k m) (z : Fin k → ℕ) (hz : Antitone z) :
    atShape y (mk k m (schur (weight z))) = if y.val = z then 1 else 0 := by
  by_cases hb : ∀ i, z i ≤ m
  · have h := atShape_basis y ⟨z,hz,hb⟩
    simpa only [basisClass,Subtype.ext_iff] using h
  · obtain ⟨i,hi⟩ := not_forall.mp hb
    have ne : y.val ≠ z := fun e => hi (e ▸ y.property.2 i)
    rw [out_of_bounds i (lt_of_not_ge hi) hz,map_zero,ite_eq_right ne]

/-- A single Pieri multiplication is multiplicity-free in these coordinates. -/
theorem atShape_sigma (y x : Shape k m) (t : ℕ) :
    atShape y (basisClass k m x * sigma k m t) = if Adds x y t then 1 else 0 := by
  rw [basisClass,product_rule x.property.1,map_sum]
  have each (d : Strip x.val t) :
      atShape y (mk k m (schur (weight (x.val + d.val.val)))) =
        if y.val = x.val + d.val.val then 1 else 0 := atShape_weight _ _ d.property.anti
  simp only [each]
  split
  next h =>
    obtain ⟨d,hd⟩ := h
    rw [Fintype.sum_eq_single d]
    · exact ite_eq_left hd.symm
    · intro q hq
      refine ite_eq_right ?_
      intro e
      exact hq (Subtype.ext (Subtype.ext (add_left_cancel (e.symm.trans hd.symm))))
  next h =>
    exact sum_eq_zero fun d _ => ite_eq_right fun e => h ⟨d,e.symm⟩

theorem transpose_sigma (x y : Shape k m) (t : ℕ) :
    atShape (dualShape y) (basisClass k m x * sigma k m t) =
    atShape (dualShape x) (basisClass k m y * sigma k m t) := by
  rw [atShape_sigma, atShape_sigma, adds_dual (x:=x),dualShape_dual]

end Schubert.Presentation
