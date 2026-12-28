module

public import ThreeGlobal.ExchangeLRProductTable
public import ThreeGlobal.ExchangeLRFactor
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Powerset

/-!
# Size and arithmetic cost of the product table

Write `P = (k+m).choose k`. There are exactly `P` states. Each multiplication
writes at most `P²` coefficients and evaluates at most `2P³` summands.
Only shapes at the requested area are stored, and the reverse pass
retains only the rows requested by the output. Between multiplications
only one vector of at most `P` coefficients survives. The top-degree
calculation uses at most `length - 2` such multiplications.

These are arithmetic counts. They do not charge matching, key construction,
hashing or sorting as additions. The final estimate also bounds the values
of individual coefficients. The dependence on the rectangle is exponential
when both sides grow.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product

variable {k m : ℕ}

private noncomputable def subsets (k m : ℕ) :
    Part k m ≃ {s : Finset (Fin (k+m)) // s.card = k} where
  toFun x := ⟨Finset.univ.image (Slice.position x),by
    rw [Finset.card_image_of_injective _ (Slice.pos_strict x).injective,
      Finset.card_univ,Fintype.card_fin]⟩
  invFun s := Slice.complement (s.val.orderEmbOfFin s.property).strictMono
  left_inv x := by
    have e := Finset.orderEmbOfFin_unique
      (s := Finset.univ.image (Slice.position x))
      (by rw [Finset.card_image_of_injective _ (Slice.pos_strict x).injective,
        Finset.card_univ,Fintype.card_fin] : _ = k)
      (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)) (Slice.pos_strict x)
    apply get_injective
    exact (congrArg Slice.label e.symm).trans (congrArg get (Slice.comp_pos x))
  right_inv s := by
    apply Subtype.ext
    change Finset.univ.image (Slice.position (Slice.complement _)) = s.val
    rw [Slice.pos_comp]
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    change i ∈ Set.range (s.val.orderEmbOfFin s.property) ↔ _
    rw [Finset.range_orderEmbOfFin]
    rfl

theorem card (k m : ℕ) : Fintype.card (Part k m) = (k+m).choose k := by
  rw [Fintype.card_congr (subsets k m), Fintype.card_finset_len, Fintype.card_fin]

theorem parts_length (k m : ℕ) : (parts k m).length = (k+m).choose k := by
  change (states k m).card = _
  rw [states_eq, Finset.card_univ,card]

theorem bucket_length (k m b : ℕ) :
    (bucket (group (parts k m)) b).length ≤ (k+m).choose k := by
  rw [bucket_group, ← parts_length]
  exact List.length_filter_le _ _

/-- The rows actually computed in a multiplication. A row label has
a direct implementation with one output vector. -/
def workRows (y : Part k m) : List (Part k m) :=
  if Row y then [y] else relevant (group (parts k m)) y (schedule (parts k m) y)

theorem workRows_le (y : Part k m) : (workRows y).length ≤ (k+m).choose k := by
  rw [workRows]
  split
  · exact Nat.choose_pos (Nat.le_add_right ..)
  apply (relevant_sublist _ _ _).length_le.trans
  rw [schedule,List.length_mergeSort,← parts_length]
  exact List.length_filter_le _ _

/-- The number of source and correction terms per output in one row. -/
def summands (x : Part k m) (b : ℕ) : ℕ :=
  let B := group (parts k m)
  if h : Row x then (bucket B b).length else
    let p := cut x (last x h)
    (bucket B (size p + b)).length +
      ((bucket B (size x)).filter fun w => alternatives x h w).length

theorem summands_le (x : Part k m) (b : ℕ) :
    summands x b ≤ 2 * (k+m).choose k := by
  rw [two_mul,summands]
  dsimp only
  split
  · exact (bucket_length k m b).trans (Nat.le_add_right ..)
  exact Nat.add_le_add (bucket_length ..) ((List.length_filter_le ..).trans (bucket_length ..))

private theorem list_bound {α : Type} (l : List α) (f : α → ℕ) {c : ℕ} (h : ∀ x, f x ≤ c) :
    (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ c]
    exact Nat.add_le_add (h x) ih

def slots (y : Part k m) (b : ℕ) : ℕ :=
  ((workRows y).map fun x => (bucket (group (parts k m)) (size x + b)).length).sum

def additions (y : Part k m) (b : ℕ) : ℕ :=
  ((workRows y).map fun x =>
    (bucket (group (parts k m)) (size x + b)).length * summands x b).sum

theorem slots_le (y : Part k m) (b : ℕ) : slots y b ≤ (k+m).choose k ^ 2 := by
  rw [slots,pow_two]
  exact (list_bound _ _ (fun x => bucket_length k m (size x + b))).trans
    (Nat.mul_le_mul_right _ (workRows_le y))

theorem additions_le (y : Part k m) (b : ℕ) :
    additions y b ≤ 2 * (k+m).choose k ^ 3 := by
  unfold additions
  apply (list_bound _ _ (fun x => Nat.mul_le_mul
    (bucket_length k m (size x + b)) (summands_le x b))).trans
  apply (Nat.mul_le_mul_right _ (workRows_le y)).trans
  exact le_of_eq (by ring)

def total : List (Part k m) → ℕ → ℕ
  | [], _ => 0
  | y :: ys, b => additions y b + total ys (size y + b)

theorem total_le (l : List (Part k m)) (b : ℕ) :
    total l b ≤ l.length * (2 * (k+m).choose k ^ 3) := by
  induction l generalizing b with
  | nil => simp [total]
  | cons x xs ih =>
    rw [total,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih _) (additions_le x b)

def degreeAdditions (l : List (Part k m)) : ℕ :=
  match arrange l with
  | _ :: x :: xs => total xs (size x)
  | _ => 0

theorem degreeAdditions_le (l : List (Part k m)) :
    degreeAdditions l ≤ (l.length - 2) * (2 * (k+m).choose k ^ 3) := by
  rw [degreeAdditions]
  split
  next _ x xs h =>
    have e := (arrange_perm l).length_eq
    rw [h,List.length_cons,List.length_cons] at e
    rw [show l.length - 2 = xs.length by omega]
    exact total_le _ _
  exact Nat.zero_le _

private def weight (l : List (Part k m)) := (l.map size).sum + l.length

private theorem strip_bound {b t : ℕ} (h : b < t) (f : Part k m → ℕ)
    (g : ∀ v, f v ≤ (k+m).choose k ^ b) (d : ℕ) (z : Part k m) :
    (∑ v : Part k m, if Strip v d z then f v else 0) ≤ (k+m).choose k ^ t := by
  have pos : 0 < (k+m).choose k := Nat.choose_pos (Nat.le_add_right ..)
  calc
    _ ≤ ∑ _v : Part k m, (k+m).choose k ^ b := by
      refine Finset.sum_le_sum fun v _ => ?_
      split
      · exact g v
      exact Nat.zero_le _
    _ = (k+m).choose k ^ (b+1) := by
      rw [Finset.sum_const, Finset.card_univ, card, smul_eq_mul, pow_succ', mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right pos h

private theorem product_le (l : List (Part k m)) :
    ∀ z : Part k m, product l z ≤ (k+m).choose k ^ weight l := by
  induction l using WellFounded.induction (measure (weight (k := k) (m := m))).wf with
  | h l ih =>
    intro z
    cases l with
    | nil => rw [product_nil]; simp only [weight,List.map_nil,List.sum_nil,List.length_nil,
                Nat.add_zero,pow_zero]; split <;> omega
    | cons y l =>
      by_cases row : Row y
      · have e : weight l < weight (y :: l) := by
          simp only [weight,List.map_cons,List.sum_cons,List.length_cons]
          omega
        rw [add_row (Slice.factor k m) l y z row]
        exact strip_bound e _ (ih l e) _ _
      have lt : weight (cut y (last y row) :: l) < weight (y :: l) := by
        have := (strip_cut (after_last row)).1
        have := last_pos row
        simp only [weight,List.map_cons,List.sum_cons,List.length_cons]
        omega
      have h := strip_bound lt _ (ih _ lt) (get y (last y row)) z
      rw [elimination_add (Slice.factor k m) l y z _ (after_last row)] at h
      exact le_trans (Nat.le_add_right ..) h

/-- Hence at most `(area + length) * ceil(log₂(P)) + 1` bits per coefficient. -/
theorem coefficient_le (l : List (Part k m)) (z : Part k m) :
    coefficient l z ≤ (k+m).choose k ^ ((l.map size).sum + l.length) := by
  rw [coefficient_eq (Slice.factor k m)]
  exact product_le l z

end ThreePlane.Compute.LR.Product
