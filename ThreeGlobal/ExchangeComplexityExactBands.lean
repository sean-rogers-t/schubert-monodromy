module

public import ThreeGlobal.ExchangeComplexityTensor

/-!
# Exact-height multipliers

A partition belongs to the band indexed by its number of nonzero rows.
The union of the bands strictly below the rectangle height has one
fewer available row. It supplies all the input rows of the strip sweeps.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Atlas.Exact

variable {k m a : ℕ} {p y : Part k m} {r : Fin k}

/-- Strict height cutoff, testing at most one row by monotonicity. -/
def below (a : ℕ) (p : Part k m) : Prop :=
  0 < a ∧ if h : a-1 < k then get p ⟨a-1,h⟩ = 0 else True

instance (a : ℕ) (p : Part k m) : Decidable (below a p) := by
  unfold below
  infer_instance

theorem below_succ : below (a+1) p ↔ ∀ i, a ≤ i.val → get p i = 0 := by
  simp only [below,Nat.succ_pos,true_and,Nat.succ_sub_one]
  split
  next h =>
    constructor
    · intro e i hi
      exact Nat.eq_zero_of_le_zero ((mono p (show (⟨a,h⟩ : Fin k) ≤ i from hi)).trans_eq e)
    exact fun u => u _ le_rfl
  next => exact ⟨fun _ i hi => by omega,fun _ => trivial⟩

theorem below_next (h : below a p) : below (a+1) p := by
  cases a with
  | zero => exact (Nat.lt_irrefl _ h.1).elim
  | succ a => exact below_succ.mpr fun i hi => below_succ.mp h i (by omega)

/-- Rows at exactly the current height. -/
def band (I : Index k m) (a : ℕ) : List (Part k m) :=
  I.items.filter fun p => below (a+1) p ∧ ¬below a p

theorem in_band (I : Index k m) :
    p ∈ band I a ↔ (∀ i, a ≤ i.val → get p i = 0) ∧ ¬below a p := by
  simp only [band,I.items_eq,List.mem_filter,mem_parts,true_and,decide_eq_true_eq,below_succ]

/-- All rows needed to invert a positive last row are in the same band. -/
theorem in_cone (I : Index k m) (positive : ¬below (r.val+1) y)
    (c : Cone y r p) : p ∈ band I r.val := by
  refine (in_band I).mpr ⟨c.short,fun h => ?_⟩
  have h₀ := h.1
  let j : Fin k := ⟨r.val-1,by omega⟩
  have hj : j < r := by change r.val-1 < r.val; omega
  have zero : get p j = 0 := by
    have e := h.2
    rw [dite_eq_left (show r.val-1 < k by omega)] at e
    exact e
  apply positive
  exact below_succ.mpr fun i hi => Nat.eq_zero_of_le_zero
    ((mono y (hj.le.trans hi)).trans ((c.dominates _ hj).trans_eq zero))

/-- Cumulative number of rows up to but excluding the specified height. -/
def prior (I : Index k m) (a : ℕ) := (I.items.filter fun p => below a p).length

theorem prior_succ (I : Index k m) (a : ℕ) :
    prior I (a+1) = prior I a + (band I a).length := by
  unfold prior band
  induction I.items with
  | nil => simp
  | cons x xs ih =>
    by_cases h : below a x
    · simp only [List.filter_cons,decide_eq_true_eq,below_next h,h,not_true_eq_false,
        and_false,ite_true,ite_false,List.length_cons,ih]
      omega
    by_cases h' : below (a+1) x <;> simp [h,h',ih,add_assoc]

theorem prior_all (I : Index k m) : prior I (k+1) = (k+m).choose k := by
  have h : ∀ x : Part k m, below (k+1) x :=
    fun x => below_succ.mpr (fun i hi => (i.isLt.not_ge hi).elim)
  simp [prior,h,I.items_eq,parts_length]

private def front (x : Part (k+1) m) : Part k m :=
  ofRows (fun i => get x i.castSucc) (fun _ _ h => mono x h) (fun _ => bound x _)

private theorem front_inj {x y : Part (k+1) m}
    (hx : below (k+1) x) (hy : below (k+1) y) (e : front x = front y) : x = y := by
  apply get_injective
  funext i
  cases i using Fin.lastCases with
  | last => exact (below_succ.mp hx _ le_rfl).trans (below_succ.mp hy _ le_rfl).symm
  | cast j => exact congrFun (congrArg get e) j

/-- A shorter partition can be padded by a zero row. -/
private def pad (x : Part k m) : Part (k+1) m :=
  ofRows (fun i => if h : i.val < k then get x ⟨i.val,h⟩ else 0)
    (by
      intro i j h
      dsimp only
      split_ifs
      · exact mono x h
      · omega
      · exact Nat.zero_le _
      · exact le_rfl)
    (fun i => by split; exact bound x _; exact Nat.zero_le _)

/-- The cumulative width bound is exact in positive height. -/
theorem prior_positive (I : Index (k+1) m) :
    prior I (k+1) = Hybrid.width (k+1) m := by
  let xs := I.items.filter fun p => below (k+1) p
  have nd : xs.Nodup := by
    unfold xs
    rw [I.items_eq]
    exact (nodup_parts _ _).filter _
  have inj : (xs.map front).Nodup := by
    apply nd.map_on
    intro x hx y hy e
    exact front_inj (of_decide_eq_true (List.mem_filter.mp hx).2)
      (of_decide_eq_true (List.mem_filter.mp hy).2) e
  have sub : xs.map front ⊆ parts k m := fun z _ => mem_parts z
  have rev : parts k m ⊆ xs.map front := by
    intro z _
    refine List.mem_map.mpr ⟨pad z,?_,?_⟩
    · apply List.mem_filter.mpr
      refine ⟨by rw [I.items_eq]; exact mem_parts _,decide_eq_true (below_succ.mpr ?_)⟩
      intro i hi
      exact dite_eq_right (not_lt.mpr hi)
    apply get_injective
    funext i
    exact dite_eq_left i.isLt
  have eq := le_antisymm (inj.length_le_of_subset sub)
    ((nodup_parts _ _).length_le_of_subset rev)
  rw [List.length_map,parts_length] at eq
  exact eq

theorem prior_le (I : Index k m) : prior I k ≤ Hybrid.width k m := by
  cases k with
  | zero => simp [prior,below]
  | succ k => exact (prior_positive I).le

end ThreePlane.Compute.LR.Product.Atlas.Exact
