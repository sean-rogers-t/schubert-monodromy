module

public import ThreeGlobal.ExchangeComplexityBudget

/-!
# Pieri transport in a full row of structure constants

Fix an input x. For each p and each possible output z, transport the
horizontal strip from the output to p. Homogeneity supplies the strip
size. We need this identity only below the grade cutoff stated here.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Atlas

variable {k m : ℕ} {x p w y z : Part k m} {r i : Fin k}

theorem area_mono (e : ∀ j, get p j ≤ get w j) : size p ≤ size w :=
  Finset.sum_le_sum fun j _ => e j

theorem available (hk : 0 < k) (hd : size z ≤ size p + size x + m) :
    (∑ v : Part k m, if across v z then binary p x v else 0) =
    ∑ w : Part k m, if across p w then binary w x z else 0 := by
  let d := size z - (size p + size x)
  let j : Fin k := ⟨0,hk⟩
  let t : Part k m := ofRows (fun i => if i = j then d else 0)
    (by intro a b ab; dsimp only; have : j.val = 0 := rfl; split_ifs <;> omega)
    (fun _ => by split; exact Nat.sub_le_iff_le_add.mpr (by omega); exact Nat.zero_le _)
  have row : Row t := by
    intro i hi
    exact ite_eq_right (by intro h; subst i; exact Nat.lt_irrefl _ hi)
  have st : size t = d := by
    rw [size,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · change (if j = j then d else 0) = d
      simp
    exact fun i _ h => ite_eq_right h
  have eq := add_row (Slice.factor k m) [p,x] t z row
  rw [st,split_pair (Slice.factor k m)] at eq
  calc
    _ = ∑ v : Part k m, if Strip v d z then product [p,x] v else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [strip_iff]
      change _ = if _ then binary p x v else 0
      by_cases h : 0 < binary p x v
      · have hv := binary_area h
        by_cases e : across v z
        · have := area_mono e.1
          simp only [e,show size v + d = size z by unfold d; omega,true_and,ite_true]
        simp [e]
      simp [Nat.eq_zero_of_not_pos h]
    _ = _ := by
      rw [← eq]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [binary_comm t p,binary_row _ _ _ row,st]
      simp only [strip_iff]
      change _ * binary w x z = _
      by_cases h : 0 < binary w x z
      · have hw := binary_area h
        by_cases e : across p w
        · have := area_mono e.1
          simp [e,show size p + d = size w by unfold d; omega]
        simp [e]
      simp [Nat.eq_zero_of_not_pos h]

/-- In the inverse pass, p lies above the frozen top r rows of y. -/
structure Cone (y : Part k m) (r : Fin k) (p : Part k m) : Prop where
  short : ∀ j, r ≤ j → get p j = 0
  dominates : ∀ j, j < r → get y j ≤ get p j

def Fits (p : Part k m) (i : Fin k) : Prop :=
  get p i < m ∧ ∀ j, j < i → get p i < get p j

instance (p : Part k m) (i : Fin k) : Decidable (Fits p i) := by
  unfold Fits; infer_instance

def bump (p : Part k m) (i : Fin k) (h : Fits p i) : Part k m :=
  ofRows (fun j => if j = i then get p i + 1 else get p j)
    (by
      intro a b ab
      dsimp only
      have u := mono p ab
      split_ifs with hb ha ha
      · exact le_rfl
      · subst b; exact h.2 a (lt_of_le_of_ne ab ha)
      · subst a; omega
      exact u)
    (fun j => by split; exact h.1; exact bound p j)

theorem raised (h : Fits p i) (j : Fin k) :
    get (bump p i h) j = if j = i then get p i + 1 else get p j := rfl

theorem Cone.raise (c : Cone y r p) (hi : i < r) (ok : Fits p i) :
    Cone y r (bump p i ok) := by
  constructor
  · intro j hj
    rw [raised,ite_eq_right (by omega),c.short j hj]
  intro j hj
  apply (c.dominates j hj).trans
  rw [raised]
  split
  next e => subst j; omega
  exact le_rfl

theorem smaller (h : across p w) (gt : get p i < get w i) : Fits p i := by
  refine ⟨gt.trans_le (bound w i),fun j hj => gt.trans_le ?_⟩
  have lt : j.val + 1 < k := by omega
  exact (mono w (show (⟨j.val+1,lt⟩ : Fin k) ≤ i from hj)).trans (h.2 j lt)

/-- A competing extension of the same total size cannot grow the last row. -/
theorem Cone.last_le (c : Cone y r p) (tail : ∀ j, r < j → get y j = 0)
    (hw : size w = size y) (le : ∀ j, get p j ≤ get w j) : get w r ≤ get y r := by
  by_contra! lt
  have u : size y < size w := by
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨r,Finset.mem_univ _,lt⟩
    rcases lt_trichotomy j r with h|h|h
    · exact (c.dominates j h).trans (le j)
    · subst j; exact lt.le
    exact (tail j h).trans_le (Nat.zero_le _)
  omega

end ThreePlane.Compute.LR.Product.Atlas
