module

public import ThreeGlobal.DualFiber
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The finite set of partitions in a rectangle

All label positions are retained. The top product functional is
extended by zero outside the prescribed total area. This permits
factorization over a fixed finite type, regardless of intermediate area.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product

open ThreePlane.Frame ThreePlane.Duality

abbrev Part (k m : ℕ) := {x : Fin k → Fin (m+1) // ∀ i j, i ≤ j → x j ≤ x i}

variable {k m : ℕ}

def get (x : Part k m) (i : Fin k) : ℕ := (x.val i).val

def size (x : Part k m) : ℕ := ∑ i, get x i

theorem mono (x : Part k m) : Antitone (get x) := fun i j h => x.property i j h

theorem bound (x : Part k m) (i : Fin k) : get x i ≤ m :=
  Nat.le_of_lt_succ (x.val i).isLt

theorem get_injective : Function.Injective (get (k := k) (m := m)) :=
  fun _ _ h => Subtype.ext (funext fun i => Fin.ext (congrFun h i))

def ofRows (v : Fin k → ℕ) (a : Antitone v) (b : ∀ i, v i ≤ m) : Part k m :=
  ⟨fun i => ⟨v i, Nat.lt_succ_of_le (b i)⟩, fun _ _ h => a h⟩

@[simp] theorem get_ofRows (v : Fin k → ℕ) (a : Antitone v) (b : ∀ i, v i ≤ m) :
    get (ofRows v a b) = v := rfl

def dual (x : Part k m) : Part k m :=
  ofRows (fun i => m - get x i.rev)
    (fun _ _ h => Nat.sub_le_sub_left (mono x (Fin.rev_le_rev.mpr h)) _)
    (fun _ => Nat.sub_le _ _)

@[simp] theorem get_dual (x : Part k m) (i : Fin k) :
    get (dual x) i = m - get x i.rev := rfl

@[simp] theorem dual_dual (x : Part k m) : dual (dual x) = x := by
  apply get_injective
  funext i
  rw [get_dual, get_dual, Fin.rev_rev, Nat.sub_sub_self (bound x i)]

theorem size_dual_add (x : Part k m) : size (dual x) + size x = k*m := by
  have e : ∑ i : Fin k, get x i.rev = size x := Equiv.sum_comp Fin.revPerm (get x)
  have g (i : Fin k) : get (dual x) i + get x i.rev = m :=
    Nat.sub_add_cancel (bound x _)
  rw [← e, size, ← Finset.sum_add_distrib]
  simp only [g, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

def labels (l : List (Part k m)) (i : Fin l.length) := get (l.get i)

theorem labels_sum (l : List (Part k m)) :
    (∑ i, ∑ j, labels l i j) = (l.map size).sum := by
  rw [← List.ofFn_getElem_eq_map, Fin.sum_ofFn]
  rfl

theorem labels_shape {l : List (Part k m)} (ar : (l.map size).sum = k*m) :
    Shape (labels l) (k+m) m :=
  ⟨rfl,fun _ => mono _,fun _ => bound _,(labels_sum l).trans ar⟩

noncomputable def top (l : List (Part k m)) : ℕ :=
  if (l.map size).sum = k*m then genericDegree ℚ (k+m) m (labels l) else 0

def Factor (k m : ℕ) : Prop :=
  ∀ l r : List (Part k m), top (l ++ r) =
    ∑ x : Part k m, top (dual x :: l) * top (x :: r)

end ThreePlane.Compute.LR.Product
