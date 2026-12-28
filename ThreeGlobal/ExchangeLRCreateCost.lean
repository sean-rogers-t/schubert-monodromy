module

public import ThreeGlobal.ExchangeLRCreateVector
public import ThreeGlobal.ExchangeLRProductBudget

/-!
# Cost of signed row creation

Count one unit per interlacing test and one per signed outer summand.
Child vectors are built once before the output scan. This arithmetic
count excludes indexing, mask generation, ordering and table access.

At height `h+1`, a mask may affect at most `h` rows. Thus successive
branching factors multiply to at most `2^(k.choose 2)`. A constant
factor covers work done at internal nodes as well as the leaves.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Create

variable {k m : ℕ}

/-- Pair tests and signed summands in `create`, starting at degree `b`. -/
def charge (I : Index k m) (b : ℕ) : ℕ → Part k m → ℕ
  | 0, _ => 0
  | n+1, y =>
    let outputs := (bucket I.layers (b + size y)).length
    if Row y then outputs * (bucket I.layers b).length
    else ∑ v ∈ choices y, (charge I b n v +
      outputs * (1 + (bucket I.layers (b + size v)).length))

/-- Only the initial `h` positions of a tail can admit a deletion. -/
theorem card_choices_short {h : ℕ} {y : Part k m} (sh : Short (h+1) y) :
    (choices y).card ≤ 2^h := by
  let := decAntitone (k := k)
  rw [choices, Finset.card_map, Finset.card_attach, removalMasks]
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_powerset]
  apply Nat.pow_le_pow_right Nat.zero_lt_two
  rw [← Finset.card_range h]
  refine Finset.card_le_card_of_injOn Fin.val ?_ (fun _ _ _ _ e => Fin.ext e)
  intro i hi
  apply Finset.mem_range.mpr
  have p := (Finset.mem_filter.mp hi).2
  by_contra! le
  rw [tail] at p
  split at p
  · exact (Nat.ne_of_gt p) (sh _ (Nat.succ_le_succ le))
  exact (Nat.lt_irrefl 0) p

/-- One scan at a leaf, and at most two scans per child internally,
in units of the square of a common bound on bucket lengths. -/
def branchFactor : ℕ → ℕ
  | 0 => 1
  | h+1 => if h = 0 then 1 else 2^h * (branchFactor h + 2)

theorem branchFactor_pos (h : ℕ) : 0 < branchFactor h := by
  cases h with
  | zero => exact Nat.zero_lt_one
  | succ h =>
    rw [branchFactor]
    split
    · exact Nat.zero_lt_one
    exact Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (by omega)

/-- Reserving four extra scans absorbs the work at every internal node. -/
theorem branchFactor_le (h : ℕ) : branchFactor h + 4 ≤ 5 * 2^(h.choose 2) := by
  induction h with
  | zero => decide
  | succ h ih =>
    by_cases e : h = 0
    · subst h; decide
    have two : 2 ≤ 2^h := by
      exact Nat.pow_le_pow_right Nat.zero_lt_two (Nat.pos_of_ne_zero e)
    rw [branchFactor,ite_eq_right e,Nat.choose_succ_succ h 1,Nat.choose_one_right,pow_add]
    calc
      _ ≤ 2^h * (branchFactor h + 2) + 2^h * 2 :=
        Nat.add_le_add_left (by omega) _
      _ = 2^h * (branchFactor h + 4) := by ring
      _ ≤ 2^h * (5 * 2^(h.choose 2)) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

/-- A bound in terms of the actual height and any common bucket width. -/
theorem charge_le_width (I : Index k m) (b : ℕ) {W : ℕ}
    (pos : 0 < W) (width : ∀ a, (bucket I.layers a).length ≤ W)
    (n : ℕ) (y : Part k m) {h : ℕ} (sh : Short h y) :
    charge I b n y ≤ branchFactor h * W^2 := by
  induction n generalizing h y with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [charge]
    dsimp only
    split
    · apply (Nat.mul_le_mul (width _) (width _)).trans
      rw [pow_two]
      exact Nat.le_mul_of_pos_left _ (branchFactor_pos h)
    next nr =>
      cases h with
      | zero => exact (nr (fun i _ => sh i (Nat.zero_le _))).elim
      | succ h =>
        have hp : h ≠ 0 := by
          rintro rfl
          exact nr (fun i hi => sh i hi)
        calc
          _ ≤ ∑ _v ∈ choices y, (branchFactor h + 2) * W^2 := by
            refine Finset.sum_le_sum fun v hv => ?_
            rw [Nat.add_mul]
            refine Nat.add_le_add (ih v (shorter sh ((mem_choices ..).mp hv))) ?_
            apply (Nat.mul_le_mul (width _) (Nat.add_le_add pos (width _))).trans
            exact le_of_eq (by ring)
          _ = (choices y).card * ((branchFactor h + 2) * W^2) := by
            rw [Finset.sum_const,smul_eq_mul]
          _ ≤ 2^h * ((branchFactor h + 2) * W^2) :=
            Nat.mul_le_mul_right _ (card_choices_short sh)
          _ = _ := by conv_rhs => rw [branchFactor,ite_eq_right hp,Nat.mul_assoc]

/-- Each degree fixes the first row after the other rows are chosen. -/
theorem charge_le (I : Index k m) (b : ℕ) (y : Part k m) :
    charge I b k y ≤ branchFactor k * ((k-1+m).choose (k-1))^2 := by
  refine charge_le_width I b (Nat.choose_pos (Nat.le_add_right ..)) ?_ k y
    (fun i h => (not_le.mpr i.isLt h).elim)
  rw [I.layers_eq,I.items_eq]
  cases k with
  | zero => exact bucket_length 0 m
  | succ k => exact bucket_length_succ k m

theorem budget_le_pow (k m : ℕ) :
    branchFactor k * ((k-1+m).choose (k-1))^2 ≤
      5 * 2^(k*(k-1)/2) * ((k+m+1)^(k-1))^2 := by
  rw [← Nat.choose_two_right]
  refine Nat.mul_le_mul ((Nat.le_add_right _ 4).trans (branchFactor_le k)) ?_
  exact Nat.pow_le_pow_left
    ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)) _

theorem charge_le_pow (I : Index k m) (b : ℕ) (y : Part k m) :
    charge I b k y ≤ 5 * 2^(k*(k-1)/2) * ((k+m+1)^(k-1))^2 :=
  (charge_le I b y).trans (budget_le_pow k m)

/-- Fold over the remaining labels, increasing the base degree after each step. -/
def totalCharge (I : Index k m) : List (Part k m) → ℕ → ℕ
  | [], _ => 0
  | y :: ys, b => charge I b k y + totalCharge I ys (b + size y)

theorem totalCharge_le (I : Index k m) (l : List (Part k m)) (b : ℕ) :
    totalCharge I l b ≤ l.length * (branchFactor k * ((k-1+m).choose (k-1))^2) := by
  induction l generalizing b with
  | nil => simp [totalCharge]
  | cons y ys ih =>
    rw [totalCharge,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih _) (charge_le I b y)

/-- Hold out the first label and seed the vector with the second. -/
def degreeCharge (I : Index k m) (l : List (Part k m)) : ℕ :=
  match arrange l with
  | _ :: x :: xs => totalCharge I xs (size x)
  | _ => 0

theorem degreeCharge_le (I : Index k m) (l : List (Part k m)) :
    degreeCharge I l ≤ (l.length - 2) * (branchFactor k * ((k-1+m).choose (k-1))^2) := by
  rw [degreeCharge]
  split
  next _ x xs h =>
    have e := (arrange_perm l).length_eq
    rw [h,List.length_cons,List.length_cons] at e
    rw [show l.length - 2 = xs.length by omega]
    exact totalCharge_le I xs (size x)
  exact Nat.zero_le _

theorem degreeCharge_le_pow (I : Index k m) (l : List (Part k m)) :
    degreeCharge I l ≤ (l.length - 2) * (5 * 2^(k*(k-1)/2) * ((k+m+1)^(k-1))^2) :=
  (degreeCharge_le I l).trans (Nat.mul_le_mul_left _ (budget_le_pow k m))

/-- Uniform in the ambient dimension for all rectangles of height at most `H`. -/
theorem degreeCharge_le_exponent {n H : ℕ} (I : Index k m) (l : List (Part k m))
    (dim : k+m ≤ n) (height : k ≤ H) :
    degreeCharge I l ≤ (l.length - 2) * (5 * 2^(H*(H-1)/2) * (n+1)^(2*H-2)) := by
  apply (degreeCharge_le_pow I l).trans
  refine Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_) ?_)
  · exact Nat.pow_le_pow_right Nat.zero_lt_two
      (Nat.div_le_div_right (Nat.mul_le_mul height (Nat.sub_le_sub_right height _)))
  rw [← pow_mul]
  exact (Nat.pow_le_pow_left (Nat.succ_le_succ dim) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega))

end ThreePlane.Compute.LR.Product.Create
