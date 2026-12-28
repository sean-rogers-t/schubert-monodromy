module

public import ThreeGlobal.ExchangeLRCreateCost
public import ThreeGlobal.ExchangeLRProductMagnitude
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Integer sizes in signed row creation

Each child vector represents a genuine product with exactly one new
label. Its entries therefore satisfy the ordinary coefficient bound,
regardless of the number of recursive calls used to compute them.
A scan contributes one further factor of the bucket width. At most
`2^(k-1)` scans enter any signed sum. The estimates hold for arbitrary
sublists and submultisets, without requiring any cancellation.

Binary lengths count magnitude bits and exclude the sign.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Create

open Magnitude

variable {k m n : ℕ} {base : State} {l : List (Part k m)} {y v : Part k m}

private theorem product_bound (xs : List (Part k m)) (z : Part k m) :
    product xs z ≤ scale k m (xs.length-1) := by
  rw [← Product.coefficient_eq (Slice.factor k m)]
  exact Magnitude.coefficient_le xs z

/-- All entries of any recursive result with sufficient fuel. -/
theorem create_le (I : Index k m) (ok : Correct base l) (sh : Short n y) (z : Part k m) :
    atPart (create I base n y) z ≤ scale k m l.length := by
  rw [create_eq I ok n y sh]
  exact product_bound (y::l) z

private theorem scan_le (I : Index k m) (b : ℕ) (f : Part k m → ℕ) (z : Part k m)
    {t : ℕ} (h : ∀ u, f u ≤ scale k m t) {xs : List ℕ}
    (sub : xs.Sublist (rowTerms (bucket I.layers b) f z)) :
    xs.sum ≤ width k m ^ (max 1 k * t + 1) := by
  have len := sub.length_le
  rw [rowTerms,List.length_map] at len
  have term (a : ℕ) (ha : a ∈ xs) : a ≤ scale k m t := by
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp (sub.subset ha)
    split
    · exact h u
    exact Nat.zero_le _
  have le := List.sum_le_length_nsmul xs _ term
  rw [smul_eq_mul] at le
  rw [pow_succ',pow_mul]
  exact le.trans (Nat.mul_le_mul_right _ (len.trans (bucket_le I b)))

/-- The direct single-row case reads the base itself. -/
theorem base_scan_le (I : Index k m) (ok : Correct base l) (z : Part k m)
    {xs : List ℕ}
    (sub : xs.Sublist (rowTerms (bucket I.layers base.degree) (atPart base.data) z)) :
    xs.sum ≤ width k m ^ (max 1 k * (l.length-1) + 1) :=
  scan_le I _ _ z (fun u => (ok.2 u).trans_le (product_bound l u)) sub

/-- Any partial sum in the nonnegative scan for a child of a signed node. -/
theorem child_scan_le (I : Index k m) (ok : Correct base l) (sh : Short (n+1) y)
    (hv : v ∈ choices y) (z : Part k m) {xs : List ℕ}
    (sub : xs.Sublist (rowTerms (bucket I.layers (base.degree + size v))
      (atPart (create I base n v)) z)) :
    xs.sum ≤ width k m ^ (max 1 k * l.length + 1) :=
  scan_le I _ _ z (create_le I ok (shorter sh ((mem_choices ..).mp hv))) sub

/-- The integer terms actually summed by `combine`, before conversion to naturals. -/
def signedTerms (I : Index k m) (base : State) (n : ℕ) (y z : Part k m) : Multiset ℤ :=
  (children y (create I base n)).map fun p => sign y p.1 *
    (liftRow (bucket I.layers (base.degree + size p.1)) (atPart p.2) z : ℤ)

theorem combine_eq_terms (I : Index k m) (base : State) (n : ℕ) (y z : Part k m) :
    combine I base.degree y (children y (create I base n)) z =
      (signedTerms I base n y z).sum.toNat := rfl

private theorem sum_bound (s : Multiset ℤ) {A : ℕ} (h : ∀ a ∈ s, a.natAbs ≤ A) :
    s.sum.natAbs ≤ s.card * A := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons,Multiset.card_cons,Nat.succ_mul,Nat.add_comm _ A]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (h a (Multiset.mem_cons_self ..))
      (ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))))

/-- The absolute value of any signed subsum, in any evaluation order.
At lower nodes there are at most `n` possible rows for a deletion. -/
theorem signed_partial_le (I : Index k m) (ok : Correct base l) (sh : Short (n+1) y)
    (z : Part k m) {s : Multiset ℤ} (sub : s ≤ signedTerms I base n y z) :
    s.sum.natAbs ≤ 2^(min n (k-1)) * width k m ^ (max 1 k * l.length + 1) := by
  have count : s.card ≤ 2^(min n (k-1)) := by
    have le := Multiset.card_le_card sub
    rw [signedTerms,Multiset.card_map,children,Multiset.card_map] at le
    refine le.trans (card_choices_short (y := y) ?_)
    intro i hi
    exact sh i (by omega)
  apply le_trans _ (Nat.mul_le_mul_right _ count)
  refine sum_bound s fun a ha => ?_
  have ht := Multiset.mem_of_le sub ha
  rw [signedTerms,children,Multiset.map_map] at ht
  obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp ht
  simp only [Function.comp_apply,sign,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow,
    Int.natAbs_neg,Int.natAbs_one,one_pow,one_mul]
  exact child_scan_le I ok sh hv z (List.Sublist.refl _)

theorem base_scan_bits (I : Index k m) (ok : Correct base l) (z : Part k m)
    {xs : List ℕ}
    (sub : xs.Sublist (rowTerms (bucket I.layers base.degree) (atPart base.data) z)) :
    bitLength xs.sum ≤ bits k m (max 1 k * (l.length-1) + 1) :=
  bits_le (base_scan_le I ok z sub)

theorem child_scan_bits (I : Index k m) (ok : Correct base l) (sh : Short (n+1) y)
    (hv : v ∈ choices y) (z : Part k m) {xs : List ℕ}
    (sub : xs.Sublist (rowTerms (bucket I.layers (base.degree + size v))
      (atPart (create I base n v)) z)) :
    bitLength xs.sum ≤ bits k m (max 1 k * l.length + 1) :=
  bits_le (child_scan_le I ok sh hv z sub)

/-- The signed accumulator needs at most one extra magnitude bit per
possible deletion row, independently of the depth already traversed. -/
theorem signed_partial_bits (I : Index k m) (ok : Correct base l) (sh : Short (n+1) y)
    (z : Part k m) {s : Multiset ℤ} (sub : s ≤ signedTerms I base n y z) :
    bitLength s.sum.natAbs ≤ min n (k-1) + bits k m (max 1 k * l.length + 1) := by
  have b := bits_le (k := k) (m := m) (r := max 1 k * l.length + 1) le_rfl
  rw [bitLength,Nat.clog_le_iff_le_pow (by decide)] at b
  rw [bitLength,Nat.clog_le_iff_le_pow (by decide),pow_add]
  apply le_trans _ (Nat.mul_le_mul_left _ b)
  rw [Nat.mul_add,Nat.mul_one]
  exact Nat.add_le_add (signed_partial_le I ok sh z sub) (Nat.pow_pos Nat.zero_lt_two)

end ThreePlane.Compute.LR.Product.Create
