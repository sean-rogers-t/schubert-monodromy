module

public import ThreeGlobal.ExchangeComplexityStripGradeTable

/-!
# Recover an upper box using only tables of codimension one

Walk from the first row to the last. At step i the mixed query ignores
row i, requires the earlier inequalities to fail, and requires the later
ones to hold. Subtracting the next answer imposes the missing inequality.
The final remainder would require every row to fail. This is impossible
on a nonempty row set when the input grade is at most the target area.
Larger grades give zero directly. All subtractions are exact in ℕ.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Grade

open ThreePlane.Compute.LR.Product.Dyadic (mass mass_zero)

variable {k m : ℕ}

def family (xs : List (Part k m)) (f : Part k m → ℕ) : Rows k → Rows k → List Block
  | _, [] => []
  | l, i::r => mixed xs f l r :: family xs f (i::l) r

def telescope (z : Part k m) : Rows k → Rows k → List Block → ℕ
  | l, i::r, t::ts => lookup t (address m l r z) - telescope z (i::l) r ts
  | _, [], _ => 0
  | _, _::_, [] => 0

theorem telescope_eq (xs : List (Part k m)) (f : Part k m → ℕ) (z : Part k m)
    (l r : Rows k) (stop : ∀ x ∈ xs, ¬ ∀ i ∈ l ++ r, get z i < get x i) :
    telescope z l r (family xs f l r) = demand xs f z l r := by
  induction r generalizing l with
  | nil =>
    rw [family,telescope,demand]
    symm
    apply mass_zero
    intro x hx
    apply ite_eq_right
    intro h
    exact stop x hx (by rw [List.append_nil]; exact h.1)
  | cons i r ih =>
    have no : ∀ x ∈ xs, ¬ ∀ j ∈ (i::l) ++ r, get z j < get x j := by
      intro x hx u
      apply stop x hx
      intro j hj
      apply u
      simp only [List.mem_append,List.mem_cons] at hj ⊢
      tauto
    rw [family,telescope,mixed_eq,pivot xs f z l r i,ih _ no,Nat.add_sub_cancel]

abbrev Cache := ℕ × List Block

@[noinline] def prepare (xs : List (Part k m)) (f : Part k m → ℕ) : Cache :=
  (if k = 0 then mass xs f else 0, family xs f [] (List.finRange k))

def upper (cache : Cache) (a : ℕ) (z : Part k m) : ℕ :=
  if a ≤ size z then
    if k = 0 then cache.1 else telescope z [] (List.finRange k) cache.2
  else 0

theorem upper_eq (xs : List (Part k m)) (f : Part k m → ℕ) (a : ℕ) (z : Part k m)
    (grade : ∀ x ∈ xs, size x = a) :
    upper (prepare xs f) a z =
      mass xs fun x => if ∀ i, get x i ≤ get z i then f x else 0 := by
  rw [upper,prepare]
  split
  next ha =>
    by_cases hk : k = 0
    · subst k
      simp
    have stop : ∀ x ∈ xs, ¬ ∀ i ∈ [] ++ List.finRange k, get z i < get x i := by
      intro x hx bad
      have lt (i : Fin k) := bad i (by simp)
      have ne : (Finset.univ : Finset (Fin k)).Nonempty :=
        ⟨⟨0,Nat.pos_of_ne_zero hk⟩,Finset.mem_univ _⟩
      have smaller : size z < size x :=
        Finset.sum_lt_sum_of_nonempty ne fun i _ => lt i
      rw [grade x hx] at smaller
      exact ha.not_gt smaller
    rw [ite_eq_right hk]
    dsimp only
    rw [telescope_eq xs f z _ _ stop]
    simp only [demand,Test,List.not_mem_nil,false_implies,implies_true,true_and,
      List.mem_finRange,true_implies]
  next ha =>
    symm
    apply mass_zero
    intro x hx
    refine ite_eq_right fun h => ha ?_
    rw [← grade x hx]
    exact Finset.sum_le_sum fun i _ => h i

theorem upper_zeta (I : Index k m) (a : ℕ) (f : Part k m → ℕ) :
    upper (prepare (bucket I.layers a) f) a =
      fun z : Part k m => atPart (Range.zeta I (memo (bucket I.layers a) f)) z := by
  funext z
  rw [upper_eq _ _ _ _ (fun x hx => (mem_bucket I a x).mp hx),Range.zeta_eq]
  simp only [memo_at,mem_bucket]
  rw [I.layers_eq,I.items_eq,mass,bucket_sum,layer,states_eq,Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> rfl

def query (cache : Cache) (a : ℕ) (z : Part k m) : ℕ :=
  Range.differences (upper cache a) Nat.sub z (Range.queryRows z) z

theorem query_eq (I : Index k m) (a : ℕ) (f : Part k m → ℕ) :
    query (prepare (bucket I.layers a) f) a = liftRow (bucket I.layers a) f := by
  funext z
  rw [query,upper_zeta]
  exact Range.query_row I a f z

end ThreePlane.Compute.LR.Product.Grade
