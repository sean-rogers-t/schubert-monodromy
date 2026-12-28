module

public import ThreeGlobal.ExchangeLRProductPart
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Nodup

/-!
# Enumerate partitions without searching arbitrary row tuples

Extend a shorter partition by each possible first row satisfying the
order condition. This visits only partitions at each depth, and no two
extensions of distinct tails can coincide.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product

variable {k m : ℕ}

def prepend (x : Part k m) (a : Fin (m+1)) : Option (Part (k+1) m) :=
  if h : ∀ i, x.val i ≤ a then
    some ⟨Fin.cons a x.val, by
      intro i j e
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact le_rfl
        | succ j => simpa using h j
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (not_le_of_gt (Fin.succ_pos i) e).elim
        | succ j => simpa using x.property i j (Fin.succ_le_succ_iff.mp e)⟩
  else none

private theorem prepend_iff {x : Part k m} {a : Fin (m+1)} {y : Part (k+1) m} :
    prepend x a = some y ↔ y.val 0 = a ∧ ∀ i, y.val i.succ = x.val i := by
  rw [prepend]
  split
  · rw [Option.some.injEq]
    constructor
    · rintro rfl
      simp
    rintro ⟨h,g⟩
    apply Subtype.ext
    funext i
    cases i using Fin.cases with
    | zero => simpa using h.symm
    | succ j => simpa using (g j).symm
  next h =>
    refine iff_of_false (by simp) ?_
    rintro ⟨g,f⟩
    apply h
    intro i
    rw [← f, ← g]
    exact y.property _ _ (Fin.zero_le _)

def parts : (k m : ℕ) → List (Part k m)
  | 0, m => [ofRows (fun _ => 0) (fun _ _ _ => le_rfl) (fun _ => Nat.zero_le m)]
  | k+1, m => (parts k m).flatMap fun x => (List.finRange (m+1)).filterMap (prepend x)

theorem mem_parts (x : Part k m) : x ∈ parts k m := by
  induction k with
  | zero =>
    rw [parts, List.mem_singleton]
    exact Subtype.ext (funext fun i => Fin.elim0 i)
  | succ k ih =>
    let y : Part k m := ⟨fun i => x.val i.succ,
      fun i j h => x.property _ _ (Fin.succ_le_succ_iff.mpr h)⟩
    rw [parts]
    exact List.mem_flatMap.mpr ⟨y,ih y,List.mem_filterMap.mpr
      ⟨x.val 0, List.mem_finRange _, prepend_iff.mpr ⟨rfl,fun _ => rfl⟩⟩⟩

theorem nodup_parts (k m : ℕ) : (parts k m).Nodup := by
  induction k with
  | zero => simp [parts]
  | succ k ih =>
    rw [parts, List.nodup_flatMap]
    constructor
    · intro x _
      refine List.Nodup.filterMap ?_ (List.nodup_finRange _)
      intro a b y h g
      exact (prepend_iff.mp h).1.symm.trans (prepend_iff.mp g).1
    apply ih.imp
    intro x y ne z hx hy
    obtain ⟨_,_,g⟩ := List.mem_filterMap.mp hx
    obtain ⟨_,_,h⟩ := List.mem_filterMap.mp hy
    exact ne (Subtype.ext (funext fun i =>
      ((prepend_iff.mp g).2 i).symm.trans ((prepend_iff.mp h).2 i)))

def states (k m : ℕ) : Finset (Part k m) := ⟨parts k m, nodup_parts k m⟩

theorem states_eq (k m : ℕ) : states k m = Finset.univ :=
  Finset.eq_univ_of_forall fun x => mem_parts x

end ThreePlane.Compute.LR.Product
