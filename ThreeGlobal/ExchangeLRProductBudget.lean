module

public import ThreeGlobal.ExchangeLRProductTransition
public import ThreeGlobal.ExchangeLRProductCost
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# Arithmetic summands in one binary support transition

`transitionAdditions` charges the lengths of the source and correction
sums in the indexed multiplication. The immediate and interlacing
branches evaluate no such sums. In the remaining branch the charge
is for one multiplication, shared across every output in the filter.

As in `Product.additions`, this counts outer summands. It excludes
constructing the index, sorting, matching, evaluating keys, and testing
the output coefficients for positivity.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product

variable {k m n H : ℕ}

/-- The left label seeds the vector. Only the right label can require
a multiplication after the orientation is fixed. -/
def supportRowAdditions (x y : Part k m) :=
  if Row y then 0 else additions y (size x)

/-- Arithmetic charge for one attempt, even if its support is empty. -/
def transitionAdditions (x y : Part k m) : ℕ :=
  match immediate x y with
  | some _ => 0
  | none =>
    if level y - size y ≤ level x - size x then supportRowAdditions x y
    else supportRowAdditions y x

/-- Pair the coefficient function with the number of terms read by
one invocation. Both components share the actual source and correction
lists chosen by `prepare`. -/
def prepareWithCost (I : Index k m) (b : ℕ) (base : Part k m → ℕ)
    (prev : Part k m → Part k m → ℕ) (y : Part k m) : (Part k m → ℕ) × ℕ :=
  if h : Row y then
    let source := bucket I.layers b
    (liftRow source base,source.length)
  else
    let p := cut y (last y h)
    let source := bucket I.layers (size p + b)
    let other := (bucket I.layers (size y)).filter fun w => alternatives y h w
    (fun z => liftRow source (prev p) z - (other.map fun w => prev w z).sum,
      source.length + other.length)

theorem prepareWithCost_eq (I : Index k m) (b : ℕ) (base : Part k m → ℕ)
    (prev : Part k m → Part k m → ℕ) (y : Part k m) :
    prepareWithCost I b base prev y =
      (prepare I.layers b base prev y, summands y b) := by
  rw [index_unique I,prepareWithCost,prepare,summands]
  dsimp only
  split <;> rfl

/-- The same output traversal as `memo` with an increment for each
evaluated coefficient. -/
def memoWithCost (xs : List (Part k m)) (f : (Part k m → ℕ) × ℕ) : Vector × ℕ :=
  xs.foldr (fun z p => (p.1.insert (key z) (f.1 z),p.2 + f.2)) (∅,0)

theorem memoWithCost_eq (xs : List (Part k m)) (f : (Part k m → ℕ) × ℕ) :
    memoWithCost xs f = (memo xs f.1, xs.length * f.2) := by
  induction xs with
  | nil => simp [memoWithCost,memo]
  | cons x xs ih =>
    rw [memoWithCost,List.foldr_cons,← memoWithCost,ih,List.length_cons,Nat.succ_mul]
    rfl

/-- A charged fold over the same relevant rows as `indexed`. -/
def fillWithCost (I : Index k m) (v : State) (T : Table × ℕ) (x : Part k m) : Table × ℕ :=
  let f := prepareWithCost I v.degree (atPart v.data) (entry T.1) x
  let out := memoWithCost (bucket I.layers (size x + v.degree)) f
  (T.1.insert (key x) out.1,T.2 + out.2)

theorem foldWithCost_eq (I : Index k m) (v : State) (T : Table) (a : ℕ)
    (xs : List (Part k m)) :
    xs.foldl (fillWithCost I v) (T,a) =
      (xs.foldl (fill I.layers v) T, a + (xs.map fun x =>
        (bucket I.layers (size x + v.degree)).length * summands x v.degree).sum) := by
  induction xs generalizing T a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,List.foldl_cons,fillWithCost,prepareWithCost_eq]
    dsimp only
    rw [memoWithCost_eq]
    dsimp only
    rw [ih,List.map_cons,List.sum_cons,Nat.add_assoc]
    rfl

/-- Augment the support calculation with the lengths of its summation
lists, using the same schedule and the same index as the multiplication. -/
def supportRowWithCost (I : Index k m) (x y : Part k m) : List (Part k m) × ℕ :=
  let zs := bucket I.layers (size x + size y)
  if Row y then (zs.filter fun z => across x z, 0)
  else
    let rows := relevant I.layers y (schedule I.items y)
    let data := rows.foldl (fillWithCost I (seed x)) (∅,0)
    (zs.filter fun z => 0 < atPart (atRow data.1 y) z, data.2)

theorem supportRowWithCost_eq (I : Index k m) (x y : Part k m) :
    supportRowWithCost I x y = (supportRow I x y, supportRowAdditions x y) := by
  rw [index_unique I]
  rw [supportRowWithCost,supportRow,supportRowAdditions]
  dsimp only
  split
  · rfl
  next h =>
    rw [foldWithCost_eq,additions,workRows,ite_eq_right h,indexed]
    dsimp only
    simp only [ite_eq_right h,zero_add]
    rfl

/-- The two outputs expose the support and the corresponding charge.
An immediate result skips orientation and the multiplication. -/
def transitionWithCost (I : Index k m) (x y : Part k m) : List (Part k m) × ℕ :=
  match immediate x y with
  | some zs => (zs,0)
  | none =>
    if level y - size y ≤ level x - size x then supportRowWithCost I x y
    else supportRowWithCost I y x

theorem transitionWithCost_eq (I : Index k m) (x y : Part k m) :
    transitionWithCost I x y = (transition x y, transitionAdditions x y) := by
  rw [← transitionAt_eq I,transitionAt,transitionWithCost,transitionAdditions]
  cases immediate x y with
  | some zs => rfl
  | none =>
    simp only [oriented]
    split <;> exact supportRowWithCost_eq _ _ _

theorem transitionAdditions_immediate {x y : Part k m} {zs : List (Part k m)}
    (h : immediate x y = some zs) : transitionAdditions x y = 0 := by
  rw [transitionAdditions,h]

/-- Zero weight below the top row is precisely the horizontal-strip case. -/
theorem excess_zero_iff (x : Part k m) : level x - size x = 0 ↔ Row x := by
  have eq : level x = (∑ i : Fin k, i.val * get x i) + size x := by
    simp only [level,size,Nat.add_mul,one_mul,Finset.sum_add_distrib]
  rw [eq,Nat.add_sub_cancel]
  constructor
  · intro e i pos
    have le := Finset.single_le_sum (s := Finset.univ)
      (f := fun j : Fin k => j.val * get x j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact Nat.eq_zero_of_not_pos fun hi => (Nat.mul_pos pos hi).not_ge (le.trans_eq e)
  intro h
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases Nat.eq_zero_or_pos i.val with z | p
  · rw [z,zero_mul]
  rw [h i p,mul_zero]

theorem transitionAdditions_row {x y : Part k m} (h : Row x ∨ Row y) :
    transitionAdditions x y = 0 := by
  rw [transitionAdditions]
  split
  · rfl
  split
  next p =>
    have hy : Row y := h.elim (fun hx => (excess_zero_iff y).mp
      (Nat.eq_zero_of_le_zero (p.trans_eq ((excess_zero_iff x).mpr hx)))) id
    rw [supportRowAdditions,ite_eq_left hy]
  next p =>
    have hx : Row x := h.resolve_right fun hy =>
      p (le_of_eq_of_le ((excess_zero_iff y).mpr hy) (Nat.zero_le _))
    rw [supportRowAdditions,ite_eq_left hx]

/-- Deleting the first row is injective on any one area. The area
determines the missing row once all the others have been read. -/
private def tailRows (x : Part (k+1) m) : Part k m :=
  ofRows (fun j => get x j.succ)
    (fun _ _ h => mono x (Fin.succ_le_succ_iff.mpr h)) (fun _ => bound x _)

private theorem tailRows_inj {x y : Part (k+1) m} (area : size x = size y)
    (e : tailRows x = tailRows y) : x = y := by
  have h : (fun i : Fin k => get x i.succ) = fun i => get y i.succ := congrArg get e
  rw [size,size,Fin.sum_univ_succ,Fin.sum_univ_succ (get y),h] at area
  apply get_injective
  funext j
  cases j using Fin.cases with
  | zero => exact Nat.add_right_cancel area
  | succ i => exact congrFun h i

/-- A uniform bound for a single area class in a nonempty-height
rectangle, one power of the ambient dimension below the total. -/
theorem bucket_length_succ (k m b : ℕ) :
    (bucket (group (parts (k+1) m)) b).length ≤ (k+m).choose k := by
  let xs := bucket (group (parts (k+1) m)) b
  have nd : xs.Nodup := by
    rw [show xs = _ from bucket_group (parts (k+1) m) b]
    exact (nodup_parts _ _).filter _
  have inj : (xs.map tailRows).Nodup := by
    apply nd.map_on
    intro x hx y hy e
    exact tailRows_inj (((mem_bucket (index (k+1) m) b x).mp hx).trans
      ((mem_bucket (index (k+1) m) b y).mp hy).symm) e
  have sub : xs.map tailRows ⊆ parts k m := fun z _ => mem_parts z
  have h := inj.length_le_of_subset sub
  rw [List.length_map,parts_length] at h
  exact h

section Width

variable {W : ℕ} (h : ∀ b, (bucket (group (parts k m)) b).length ≤ W)
include h

theorem summands_le_width (x : Part k m) (b : ℕ) :
    summands x b ≤ 2 * W := by
  rw [two_mul,summands]
  dsimp only
  split
  · exact (h b).trans (Nat.le_add_right ..)
  exact Nat.add_le_add (h _) ((List.length_filter_le ..).trans (h _))

/-- There are at most `W` outputs in each scheduled row, each with
at most `W` source terms and `W` correction terms. -/
theorem additions_le_width (y : Part k m) (b : ℕ) :
    additions y b ≤ 2 * (workRows y).length * W^2 := by
  rw [additions]
  induction workRows y with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons]
    apply (Nat.add_le_add (Nat.mul_le_mul (h _) (summands_le_width h x b)) ih).trans
    exact le_of_eq (by ring)

theorem supportRowAdditions_le_width (x y : Part k m) :
    supportRowAdditions x y ≤ 2 * (k+m).choose k * W^2 := by
  rw [supportRowAdditions]
  split
  · exact Nat.zero_le _
  exact (additions_le_width h y (size x)).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (workRows_le _)))

theorem transitionAdditions_le_width (x y : Part k m) :
    transitionAdditions x y ≤ 2 * (k+m).choose k * W^2 := by
  rw [transitionAdditions]
  split
  · exact Nat.zero_le _
  split <;> exact supportRowAdditions_le_width h _ _

end Width

/-- The charge is at most that of one indexed multiplication. -/
theorem transitionAdditions_le (x y : Part k m) :
    transitionAdditions x y ≤ 2 * (k+m).choose k ^ 3 := by
  apply (transitionAdditions_le_width (bucket_length k m) x y).trans
  exact le_of_eq (by ring)

/-- Refine the cubic bound using the fixed area of each output row. -/
theorem transitionAdditions_le_succ (x y : Part (k+1) m) :
    transitionAdditions x y ≤ 2 * (k+1+m).choose (k+1) * (k+m).choose k ^ 2 :=
  transitionAdditions_le_width (bucket_length_succ k m) x y

private theorem choose_pow {a b : ℕ} (ha : a ≤ n) (hb : b ≤ H) :
    a.choose b ≤ (n+1)^H :=
  (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (Nat.le_succ_of_le ha) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos n) hb))

theorem transitionAdditions_le_pow (x y : Part k m) (dim : k+m ≤ n) (height : k ≤ H) :
    transitionAdditions x y ≤ 2 * ((n+1)^H)^3 :=
  (transitionAdditions_le x y).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (choose_pow dim height) 3))

/-- For a positive height bound, two factors have one lower power. -/
theorem transitionAdditions_le_pow_pred (x y : Part k m) (dim : k+m ≤ n) (height : k ≤ H) :
    transitionAdditions x y ≤ 2 * (n+1)^H * ((n+1)^(H-1))^2 := by
  cases k with
  | zero =>
    rw [transitionAdditions_row (x := x) (y := y) (.inl (fun i => Fin.elim0 i))]
    exact Nat.zero_le _
  | succ k =>
    apply (transitionAdditions_le_succ x y).trans
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (choose_pow dim height))
      (Nat.pow_le_pow_left (choose_pow (by omega) (by omega)) _)

/-- The area refinement reduces the exponent from `3H` to `3H-2`
when the height bound is positive. -/
theorem transitionAdditions_le_exponent (x y : Part k m) (dim : k+m ≤ n) (height : k ≤ H) :
    transitionAdditions x y ≤ 2 * (n+1)^(3*H-2) := by
  apply (transitionAdditions_le_pow_pred x y dim height).trans
  rw [Nat.mul_assoc,← pow_mul,← pow_add,show H + (H-1)*2 = 3*H-2 by omega]

/-- One charged execution yields the exact binary support and satisfies
the arithmetic bound for its rectangle. -/
theorem transitionWithCost_spec (I : Index k m) (x y : Part k m) :
    (transitionWithCost I x y).1 = transition x y ∧
    (transitionWithCost I x y).2 ≤ 2 * (k+m).choose k ^ 3 := by
  rw [transitionWithCost_eq]
  exact ⟨rfl,transitionAdditions_le x y⟩

end ThreePlane.Compute.LR.Product
