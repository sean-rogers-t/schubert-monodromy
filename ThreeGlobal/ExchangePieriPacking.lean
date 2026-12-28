module

public import ThreeGlobal.ExchangePieriTwo

/-!
# Packing the two-row normal positions

Reserve one row for each column of height two. Lay the remaining
height-one columns consecutively on a strip of length 2w and fold
the second half onto the first. A label of weight at most w never
occurs twice on one folded row. Each such row has at most two labels.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.Pieri

open ThreePlane.Frame

variable {ι : Type} [Fintype ι] {m n : ℕ} {a : ι → Fin 2 → ℕ}

def first (s : Shape a n m) (i : ι) : Fin n :=
  ⟨m - a i 0,by have := s.size; omega⟩

def last (s : Shape a n m) (i : ι) : Fin n :=
  ⟨m + 1 - a i 1,by have := s.size; omega⟩

theorem first_lt_last (s : Shape a n m) (i : ι) : first s i < last s i := by
  have := s.bound i 0
  have := weight_add s i
  rw [Fin.lt_def,first,last]
  dsimp
  omega

/-- Coordinate permutation for each flag. In every normal row
two entries of one flag, or one entry each of at most two flags,
can be prescribed. -/
structure Packing (s : Shape a n m) where
  order : ι → Equiv.Perm (Fin n)
  low : ∀ i, (order i (first s i)).val = 0
  high : ∀ i, (order i (last s i)).val = 1
  single : ∀ r : Fin n, 2 ≤ r.val → ∀ i j,
    last s i < (order i).symm r → first s j < (order j).symm r → i = j
  pair : ∀ r : Fin n, 2 ≤ r.val → ∀ i j l,
    first s i < (order i).symm r → first s j < (order j).symm r →
      first s l < (order l).symm r → i = j ∨ i = l ∨ j = l

private def before (i : ι) :=
  Finset.univ.filter fun j => Fintype.equivFin ι j < Fintype.equivFin ι i

private def offset (f : ι → ℕ) (i : ι) := ∑ j ∈ before i, f j

private theorem ends (f : ι → ℕ) (i : ι) : offset f i + f i ≤ ∑ j, f j := by
  classical
  have e := Finset.sum_le_sum_of_subset (f := f) (Finset.subset_univ (insert i (before i)))
  rwa [Finset.sum_insert (by simp [before]),add_comm] at e

private theorem earlier (f : ι → ℕ) (i j : ι)
    (h : Fintype.equivFin ι i < Fintype.equivFin ι j) : offset f i + f i ≤ offset f j := by
  classical
  have sub : insert i (before i) ⊆ before j := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_trans (Finset.mem_filter.mp hu).2 h⟩
  have e := Finset.sum_le_sum_of_subset (f := f) sub
  rwa [Finset.sum_insert (by simp [before]),add_comm] at e

private theorem unique_slot (f : ι → ℕ) {i j : ι} {t : ℕ}
    (a : offset f i ≤ t) (b : t < offset f i + f i)
    (c : offset f j ≤ t) (d : t < offset f j + f j) : i = j := by
  rcases lt_trichotomy (Fintype.equivFin ι i) (Fintype.equivFin ι j) with l | e | g
  · have := earlier f i j l
    omega
  · exact (Fintype.equivFin ι).injective e
  have := earlier f j i g
  omega

private def fold (w x : ℕ) := if x < w then x else x - w

private theorem fold_lt {x w : ℕ} (hx : x < 2*w) : fold w x < w := by
  unfold fold
  split <;> omega

private theorem fold_cases {x w : ℕ} : x = fold w x ∨ x = fold w x + w := by
  unfold fold
  split <;> omega

private theorem augment {α : Type} [Fintype α] {p : α → Prop}
    (f : Subtype p → α) (hi : Function.Injective f) :
    ∃ σ : Equiv.Perm α, ∀ r (hr : p r), σ r = f ⟨r,hr⟩ := by
  classical
  let q : α → Prop := fun x => x ∈ Set.range f
  let e : Subtype p ≃ Subtype q := Equiv.ofInjective f hi
  let d : {x // ¬p x} ≃ {x // ¬q x} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl]
    exact congrArg (fun t => Fintype.card α - t) (Fintype.card_congr e))
  refine ⟨e.subtypeCongr d,fun r hr => ?_⟩
  simp [Equiv.subtypeCongr,hr,e]

variable (s : Shape a n m)

private def unfolded (i : ι) (r : Fin n) :=
  offset (weight a) i + (r.val - (first s i).val - 1)

private def block (i : ι) (r : Fin n) :=
  offset (fun j => a j 1) i + (r.val - (last s i).val - 1)

private def slot (i : ι) (r : Fin n) :=
  if r = first s i then 0 else if r = last s i then 1
  else if r < last s i then 2 + fold (width m a) (unfolded s i r)
  else 2 + width m a + block s i r

private theorem unfolded_bounds (i : ι) {r : Fin n} (lo : first s i < r) (hi : r < last s i) :
    offset (weight a) i ≤ unfolded s i r ∧
    unfolded s i r < offset (weight a) i + weight a i ∧
    unfolded s i r < 2*width m a := by
  have e := ends (weight a) i
  rw [(areas s).2] at e
  have := weight_add s i
  have := s.bound i 0
  rw [Fin.lt_def] at lo hi
  dsimp [unfolded,first,last] at lo hi ⊢
  omega

private theorem block_bounds (i : ι) {r : Fin n} (lo : last s i < r) :
    offset (fun j => a j 1) i ≤ block s i r ∧
    block s i r < offset (fun j => a j 1) i + a i 1 ∧
    block s i r < ∑ j, a j 1 := by
  have e := ends (fun j => a j 1) i
  have := s.size
  have := s.bound i 1
  rw [Fin.lt_def] at lo
  dsimp [block,last] at lo ⊢
  omega

private theorem slot_bound (i : ι) (r : Fin n) (hr : first s i ≤ r) : slot s i r < n := by
  have := s.size
  have := (areas s).1
  unfold slot
  split
  · omega
  split
  · omega
  split
  next hi =>
    have := fold_lt (unfolded_bounds s i (show first s i < r by omega) hi).2.2
    omega
  have := (block_bounds s i (show last s i < r by omega)).2.2
  omega

private theorem middle (i : ι) {r : Fin n} (lo : first s i < r) (hi : r < last s i) :
    slot s i r = 2 + fold (width m a) (unfolded s i r) := by
  simp [slot,lo.ne',hi.ne,hi]

private theorem tail (i : ι) {r : Fin n} (hi : last s i < r) :
    slot s i r = 2 + width m a + block s i r := by
  simp [slot,hi.ne',(lt_trans (first_lt_last s i) hi).ne',hi.not_gt]

private theorem slot_injective (ok : ∀ i, weight a i ≤ width m a)
    (i : ι) {r t : Fin n} (hr : first s i ≤ r) (ht : first s i ≤ t)
    (e : slot s i r = slot s i t) : r = t := by
  have u := first_lt_last s i
  have sr (c : Fin n) : slot s i c = 0 ↔ c = first s i := by
    unfold slot
    split_ifs <;> constructor <;> intro h <;> first | contradiction | omega
  have tr (c : Fin n) : slot s i c = 1 ↔ c = last s i := by
    unfold slot
    split_ifs <;> constructor <;> intro h <;> first | contradiction | omega
  by_cases z : slot s i r = 0
  · exact ((sr r).mp z).trans ((sr t).mp (e.symm.trans z)).symm
  by_cases o : slot s i r = 1
  · exact ((tr r).mp o).trans ((tr t).mp (e.symm.trans o)).symm
  have hr' : first s i < r := lt_of_le_of_ne hr (Ne.symm (mt (sr r).mpr z))
  have ht' : first s i < t := lt_of_le_of_ne ht (Ne.symm (mt (sr t).mpr (e ▸ z)))
  rcases lt_or_gt_of_ne (mt (tr r).mpr o) with r1 | r2 <;>
    rcases lt_or_gt_of_ne (mt (tr t).mpr (e ▸ o)) with t1 | t2
  · rw [middle s i hr' r1,middle s i ht' t1] at e
    have rB := unfolded_bounds s i hr' r1
    have tB := unfolded_bounds s i ht' t1
    have := ok i
    have eq : unfolded s i r = unfolded s i t := by
      rcases (fold_cases (x := unfolded s i r) (w := width m a)) with h|h <;>
        rcases (fold_cases (x := unfolded s i t) (w := width m a)) with v|v <;> omega
    unfold unfolded at eq
    omega
  · rw [middle s i hr' r1,tail s i t2] at e
    have := fold_lt (unfolded_bounds s i hr' r1).2.2
    omega
  · rw [tail s i r2,middle s i ht' t1] at e
    have := fold_lt (unfolded_bounds s i ht' t1).2.2
    omega
  rw [tail s i r2,tail s i t2] at e
  unfold block at e
  omega

private theorem reorder (ok : ∀ i, weight a i ≤ width m a)
    (i : ι) : ∃ σ : Equiv.Perm (Fin n), ∀ r, first s i ≤ r → (σ r).val = slot s i r := by
  let f : {r : Fin n // first s i ≤ r} → Fin n :=
    fun r => ⟨slot s i r.val,slot_bound s i _ r.property⟩
  have hf : Function.Injective f :=
    fun r t e => Subtype.ext (slot_injective s ok i r.property t.property (congrArg Fin.val e))
  obtain ⟨σ,h⟩ := augment f hf
  exact ⟨σ,fun r hr => congrArg Fin.val (h r hr)⟩

/-- Every list satisfying the polygon inequalities admits the packing.
The arithmetic also covers w = 0, because no row is then folded. -/
theorem packing_exists (ok : ∀ i, weight a i ≤ width m a) :
    Nonempty (Packing s) := by
  choose σ hσ using reorder s ok
  have low (i) : (σ i (first s i)).val = 0 := by
    rw [hσ i _ le_rfl]
    simp [slot]
  have high (i) : (σ i (last s i)).val = 1 := by
    rw [hσ i _ (first_lt_last s i).le]
    simp [slot,(first_lt_last s i).ne']
  have loc (i) (r : Fin n) (lo : first s i < (σ i).symm r) :
      r.val = slot s i ((σ i).symm r) := by
    simpa only [Equiv.apply_symm_apply] using hσ i _ lo.le
  have mid (i) (r : Fin n) (lo : first s i < (σ i).symm r)
      (hi : (σ i).symm r < last s i) :
      r.val = 2 + fold (width m a) (unfolded s i ((σ i).symm r)) ∧
      r.val < 2 + width m a := by
    rw [loc i r lo,middle s i lo hi]
    exact ⟨rfl,Nat.add_lt_add_left (fold_lt (unfolded_bounds s i lo hi).2.2) _⟩
  have upper (i) (r : Fin n) (hi : last s i < (σ i).symm r) :
      r.val = 2 + width m a + block s i ((σ i).symm r) :=
    (loc i r (lt_trans (first_lt_last s i) hi)).trans (tail s i hi)
  have no (i) (r : Fin n) (hr : 2 ≤ r.val) : (σ i).symm r ≠ last s i := by
    intro bad
    have e := congrArg Fin.val ((σ i).symm_apply_eq.mp bad)
    rw [high] at e
    omega
  have once (r : Fin n) (hr : 2 ≤ r.val) (i j)
      (hi : last s i < (σ i).symm r) (hj : first s j < (σ j).symm r) : i = j := by
    have eq := upper i r hi
    rcases lt_or_gt_of_ne (no j r hr) with mj|uj
    · have := (mid j r hj mj).2
      omega
    have bj := block_bounds s j uj
    have bi := block_bounds s i hi
    have e := Nat.add_left_cancel (eq.symm.trans (upper j r uj))
    rw [← e] at bj
    exact unique_slot _ bi.1 bi.2.1 bj.1 bj.2.1
  refine ⟨σ,low,high,once,fun r hr i j l hi hj hl => ?_⟩
  rcases lt_or_gt_of_ne (no i r hr) with mi|ui
  swap
  · exact .inl (once r hr i j ui hj)
  rcases lt_or_gt_of_ne (no j r hr) with mj|uj
  swap
  · exact .inl (once r hr j i uj hi).symm
  rcases lt_or_gt_of_ne (no l r hr) with ml|ul
  swap
  · exact .inr (.inl (once r hr l i ul hi).symm)
  let f := fun u => unfolded s u ((σ u).symm r)
  have cases (u) (lo : first s u < (σ u).symm r) (hp : (σ u).symm r < last s u) :
      f u = r.val - 2 ∨ f u = r.val - 2 + width m a := by
    have he : r.val - 2 = fold (width m a) (f u) := by
      rw [(mid u r lo hp).1,Nat.add_sub_cancel_left]
    rw [he]
    exact fold_cases
  have same (u v) (lu : first s u < (σ u).symm r) (hu : (σ u).symm r < last s u)
      (lv : first s v < (σ v).symm r) (hv : (σ v).symm r < last s v)
      (e : f u = f v) : u = v := by
    have bu := unfolded_bounds s u lu hu
    have bv := unfolded_bounds s v lv hv
    dsimp only [f] at e
    rw [← e] at bv
    exact unique_slot _ bu.1 bu.2.1 bv.1 bv.2.1
  have h : f i = f j ∨ f i = f l ∨ f j = f l := by
    have := cases i hi mi
    have := cases j hj mj
    have := cases l hl ml
    omega
  exact h.imp (same i j hi mi hj mj) (Or.imp (same i l hi mi hl ml) (same j l hj mj hl ml))

end ThreePlane.Compute.Pieri
