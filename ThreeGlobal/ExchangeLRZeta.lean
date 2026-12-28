module

public import ThreeGlobal.ExchangeLRNaturalOrder

/-!
# Cumulative sums on partitions

Release one row at a time from the top down. The native enumeration
places every predecessor before its successor. Each of the k passes
uses the existing list directly, with no sorting or grid padding.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Range

variable {k m : ℕ}

def partialSum (f : Part k m → ℕ) (r : ℕ) (z : Part k m) :=
  ∑ x : Part k m, if Reach r x z then f x else 0

theorem start (f : Part k m → ℕ) (z : Part k m) : partialSum f 0 z = f z := by
  have e (x : Part k m) : Reach 0 x z ↔ x = z := by
    exact ⟨fun h => get_injective (funext fun i => h.2 i (Nat.zero_le _)),
      by rintro rfl; exact ⟨fun _ => le_rfl,fun _ _ => rfl⟩⟩
  simp [partialSum,e]

theorem finish (f : Part k m → ℕ) (z : Part k m) :
    partialSum f k z = ∑ x : Part k m, if (∀ i, get x i ≤ get z i) then f x else 0 := by
  have e (x : Part k m) : Reach k x z ↔ (∀ i, get x i ≤ get z i) :=
    ⟨fun h => h.1,fun h => ⟨h,fun i hi => (not_le.mpr i.isLt hi).elim⟩⟩
  simp only [partialSum,e]

theorem update_eq (f : Part k m → ℕ) (i : Fin k) (z : Part k m) :
    partialSum f (i.val+1) z = partialSum f i.val z +
      match prev i z with
      | none => 0
      | some y => partialSum f (i.val+1) y := by
  cases h : prev i z with
  | none => simp only [Nat.add_zero,partialSum,prev_none h]
  | some y =>
    simp only [partialSum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e := prev_disjoint h x
    simp only [prev_some h]
    by_cases b : Reach i.val x z
    · simp [b,show ¬ Reach (i.val+1) x y from fun u => e ⟨b,u⟩]
    simp [b]

/-- The index already gives a valid traversal order for every pass. -/
def sorted (I : Index k m) := I.items

theorem sorted_mem (I : Index k m) (z : Part k m) : z ∈ sorted I := by
  rw [sorted, I.items_eq]
  exact mem_parts z

theorem sorted_nodup (I : Index k m) : (sorted I).Nodup := by
  rw [sorted, I.items_eq]
  exact nodup_parts k m

theorem sorted_order (I : Index k m) :
    (sorted I).Pairwise fun x y => ∀ i, prev i x ≠ some y := by
  rw [sorted, I.items_eq]
  exact parts_prev k m

def insert (base : Vector) (i : Fin k) (out : Vector) (z : Part k m) : Vector :=
  let d := match prev i z with
    | none => 0
    | some y => atPart out y
  out.insert (key z) (atPart base z + d)

theorem fold_direct (f : Part k m → ℕ) (i : Fin k) (base : Vector)
    (base_ok : ∀ z, atPart base z = partialSum f i.val z)
    (xs : List (Part k m)) (out : Vector)
    (ordered : xs.Pairwise fun a b => ∀ j, prev j a ≠ some b)
    (ok : ∀ y : Part k m, y ∉ xs → atPart out y = partialSum f (i.val+1) y) :
    ∀ z : Part k m, atPart (xs.foldl (insert base i) out) z = partialSum f (i.val+1) z := by
  induction xs generalizing out with
  | nil => exact fun z => ok z (by simp)
  | cons x xs ih =>
    obtain ⟨lo,rest⟩ := List.pairwise_cons.mp ordered
    rw [List.foldl_cons]
    apply ih _ rest
    intro z hz
    by_cases h : x = z
    · subst z
      rw [insert]
      dsimp only
      rw [atPart,Std.HashMap.getD_insert,ite_eq_left (beq_iff_eq.mpr rfl),update_eq,base_ok]
      cases p : prev i x with
      | none => rfl
      | some y =>
        have n : y ∉ x :: xs := by
          intro hy
          rcases List.mem_cons.mp hy with rfl|a
          · exact lt_irrefl _ (prev_lt p)
          exact lo y a i p
        simp only [ok y n]
    · rw [insert]
      dsimp only
      rw [atPart,Std.HashMap.getD_insert,ite_eq_right (fun e => h (key_injective (beq_iff_eq.mp e)))]
      exact ok z (by simp [Ne.symm h,hz])

/-- A traversal by nondecreasing area is also valid. -/
theorem fold (f : Part k m → ℕ) (i : Fin k) (base : Vector)
    (base_ok : ∀ z, atPart base z = partialSum f i.val z)
    (xs : List (Part k m)) (out : Vector)
    (ordered : xs.Pairwise fun a b => size a ≤ size b)
    (ok : ∀ y : Part k m, y ∉ xs → atPart out y = partialSum f (i.val+1) y) :
    ∀ z : Part k m, atPart (xs.foldl (insert base i) out) z = partialSum f (i.val+1) z := by
  refine fold_direct f i base base_ok xs out (ordered.imp ?_) ok
  intro x y le j p
  exact (prev_lt p).not_ge le

def passes (xs : List (Part k m)) (base : Vector) : (n : ℕ) → n ≤ k → Vector
  | 0, _ => base
  | n+1, h =>
    let a := passes xs base n (Nat.le_of_succ_le h)
    xs.foldl (insert a ⟨n,h⟩) ∅

theorem passes_eq (I : Index k m) (base : Vector) (n : ℕ) (h : n ≤ k) (z : Part k m) :
    atPart (passes (sorted I) base n h) z = partialSum (atPart base) n z := by
  induction n generalizing z with
  | zero => exact (start _ _).symm
  | succ n ih =>
    rw [passes]
    exact fold_direct (atPart base) ⟨n,h⟩ _ (ih _) _ ∅ (sorted_order I)
      (fun y a => (a (sorted_mem I y)).elim) z

@[noinline] def zeta (I : Index k m) (base : Vector) := passes (sorted I) base k le_rfl

theorem zeta_eq (I : Index k m) (base : Vector) (z : Part k m) :
    atPart (zeta I base) z =
      ∑ x : Part k m, if (∀ i, get x i ≤ get z i) then atPart base x else 0 :=
  (passes_eq I base k le_rfl z).trans (finish _ z)

theorem visits (I : Index k m) :
    k * (sorted I).length = k * (k+m).choose k := by
  rw [sorted,I.items_eq,parts_length]

end ThreePlane.Compute.LR.Product.Range
