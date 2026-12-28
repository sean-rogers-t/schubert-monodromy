import checks.RectangleGrow
import checks.OptimalRectangle
import checks.RectangleSearch

/-! Exact inverse monodromy, simultaneously on all Grassmannians.
The table is finite even though the rectangles and numbers of flags
are unrestricted. This is a computability result. -/

namespace RectangleSearch

open ThreePlane ThreePlane.Compute ThreePlane.Exchange.Algorithm.Extension
open OptimalRectangle

def Occurs (xs : Levels) (k m : ℕ) : Prop :=
  ∃ l d, Compute.classify k m l = .positive d xs

theorem exact_search (xs : Levels) (k m : ℕ) :
    (search k m xs).isSome = true ↔ Occurs xs k m := by
  rw [search_iff]
  constructor
  · rintro ⟨l,d,_,h⟩
    exact ⟨l,d,h⟩
  rintro ⟨l,d,h⟩
  obtain ⟨u,len,ans⟩ := bound h
  exact ⟨u,d,len,ans⟩

theorem Occurs.mono {xs : Levels} {k m a b : ℕ} (o : Occurs xs k m) (ha : k ≤ a) (hb : m ≤ b) :
    Occurs xs a b := by
  obtain ⟨l,d,h⟩ := o
  obtain ⟨u,hu⟩ := enlarge h ha hb
  exact ⟨u,d,hu⟩

/-- Outside the central square the smaller side test is exact. -/
theorem exterior (xs : Levels) {k m : ℕ} (big : width xs ≤ max k m) :
    Occurs xs k m ↔ allowed xs ∧ height xs ≤ min k m := by
  constructor
  · rintro ⟨l,d,h⟩
    exact ⟨(necessary h).1,(necessary h).2.1⟩
  rintro ⟨ok,small⟩
  rcases le_max_iff.mp big with hk|hm
  · obtain ⟨l,_,ans⟩ := sufficient xs ok (small.trans (min_le_right ..)) hk
    exact ⟨_,_,transpose_positive ans⟩
  obtain ⟨l,_,ans⟩ := sufficient xs ok (small.trans (min_le_left ..)) hm
  exact ⟨l,_,ans⟩

theorem clamp (xs : Levels) (k m : ℕ) :
    Occurs xs (min k (width xs)) (min m (width xs)) ↔ Occurs xs k m := by
  constructor
  · exact fun h => h.mono (min_le_left ..) (min_le_left ..)
  intro h
  by_cases big : width xs ≤ max k m
  · obtain ⟨ok,hk⟩ := (exterior xs big).mp h
    have := width_ge xs ok
    exact (exterior xs (by omega)).mpr ⟨ok,by omega⟩
  rwa [min_eq_left (by omega : k ≤ width xs),min_eq_left (by omega : m ≤ width xs)]

def fits (xs : Levels) (k m : ℕ) : Bool :=
  if xs.all (fun a => decide (1 ≤ a.2 ∧ 2*a.2 ≤ a.1)) ∧ height xs ≤ min k m then
    if width xs ≤ max k m then true else (search k m xs).isSome
  else false

theorem fits_iff (xs : Levels) (k m : ℕ) : fits xs k m = true ↔ Occurs xs k m := by
  have t : (xs.all (fun a => decide (1 ≤ a.2 ∧ 2*a.2 ≤ a.1)) = true) ↔ allowed xs := by
    simp [allowed]
  rw [fits]
  split
  next ok =>
    split
    next h => exact iff_of_true rfl ((exterior xs h).mpr ⟨t.mp ok.1,ok.2⟩)
    exact exact_search xs k m
  next h =>
    refine iff_of_false (by decide) ?_
    rintro ⟨l,d,a⟩
    exact h ⟨t.mpr (necessary a).1,(necessary a).2.1⟩

def grid (xs : Levels) : Finset (ℕ × ℕ) :=
  let a := Finset.range (width xs + 1)
  (a ×ˢ a).filter fun p => fits xs p.1 p.2

theorem mem_grid (xs : Levels) (k m : ℕ) :
    (k,m) ∈ grid xs ↔ k ≤ width xs ∧ m ≤ width xs ∧ Occurs xs k m := by
  simp [grid,Finset.mem_product,fits_iff,and_assoc]

/-- One computable finite table, exact for every rectangle. -/
theorem grid_spec (xs : Levels) (k m : ℕ) :
    (min k (width xs),min m (width xs)) ∈ grid xs ↔
      ∃ l d, Compute.classify k m l = .positive d xs := by
  rw [mem_grid,clamp, and_iff_right (min_le_right ..),and_iff_right (min_le_right ..)]
  rfl

def dimensions (xs : Levels) := (grid xs).image fun p => p.1+p.2

def leastAmbient (xs : Levels) : Option ℕ :=
  if h : (dimensions xs).Nonempty then some ((dimensions xs).min' h) else none

theorem feasible (xs : Levels) : (dimensions xs).Nonempty ↔ allowed xs := by
  rw [dimensions,Finset.image_nonempty]
  constructor
  · rintro ⟨⟨k,m⟩,p⟩
    obtain ⟨_,_,l,d,h⟩ := (mem_grid ..).mp p
    exact (necessary h).1
  intro ok
  have le := width_ge xs ok
  obtain ⟨l,_,ans⟩ := sufficient xs ok le_rfl le_rfl
  exact ⟨_,(mem_grid ..).mpr ⟨le,le_rfl,l,_,ans⟩⟩

theorem leastAmbient_spec (xs : Levels) (n : ℕ) :
    leastAmbient xs = some n ↔ IsLeast {t | ∃ k m, Occurs xs k m ∧ k+m=t} n := by
  have p (h : (dimensions xs).Nonempty) :
      IsLeast {t | ∃ k m, Occurs xs k m ∧ k+m=t} ((dimensions xs).min' h) := by
    constructor
    · obtain ⟨⟨k,m⟩,hm,eq⟩ := Finset.mem_image.mp (Finset.min'_mem (dimensions xs) h)
      exact ⟨k,m,((mem_grid ..).mp hm).2.2,eq⟩
    rintro t ⟨k,m,o,rfl⟩
    exact (Finset.min'_le _ _ (Finset.mem_image_of_mem _ ((grid_spec ..).mpr o))).trans
      (Nat.add_le_add (min_le_left ..) (min_le_left ..))
  unfold leastAmbient
  split
  next h =>
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ p h,fun hn => (p h).unique hn⟩
  next h =>
    refine iff_of_false (by simp) ?_
    intro hn
    obtain ⟨k,m,⟨l,d,a⟩,_⟩ := hn.1
    exact h ((feasible xs).mpr (necessary a).1)

/-- All ambient dimensions after the minimum occur. -/
theorem ambient_tail {xs : Levels} {n : ℕ} (h : leastAmbient xs = some n) (t : ℕ) :
    (∃ k m, Occurs xs k m ∧ k+m=t) ↔ n ≤ t := by
  have p := (leastAmbient_spec ..).mp h
  refine ⟨fun q => p.2 q,fun ht => ?_⟩
  obtain ⟨k,m,o,rfl⟩ := p.1
  exact ⟨k,t-k,o.mono le_rfl (by omega),by omega⟩

def flagBudgets (xs : Levels) (k m : ℕ) : Finset ℕ :=
  (Finset.range (k*m+1)).filter fun b => (visit k m xs b []).isSome

def leastLabels (xs : Levels) (k m : ℕ) : Option ℕ :=
  if h : (flagBudgets xs k m).Nonempty then some ((flagBudgets xs k m).min' h) else none

theorem mem_budgets (xs : Levels) (k m b : ℕ) :
    b ∈ flagBudgets xs k m ↔ b ≤ k*m ∧
      ∃ (l : Partitions) (d : ℕ), l.length ≤ b ∧ Compute.classify k m l = .positive d xs := by
  simp [flagBudgets,budget_iff]

private theorem candidate {xs : Levels} {k m d : ℕ} {l : Partitions}
    (h : Compute.classify k m l = .positive d xs) :
    ∃ b ∈ flagBudgets xs k m, b ≤ l.length := by
  by_cases small : l.length ≤ k*m
  · exact ⟨l.length,(mem_budgets ..).mpr ⟨small,l,d,le_rfl,h⟩,le_rfl⟩
  obtain ⟨u,len,ans⟩ := bound h
  exact ⟨k*m,(mem_budgets ..).mpr ⟨le_rfl,u,d,len,ans⟩,by omega⟩

theorem leastLabels_spec (xs : Levels) (k m b : ℕ) :
    leastLabels xs k m = some b ↔ IsLeast {r | ∃ (l : Partitions) (d : ℕ),
      l.length = r ∧ Compute.classify k m l = .positive d xs} b := by
  unfold leastLabels
  split
  next h =>
    have p : IsLeast {r | ∃ (l : Partitions) (d : ℕ), l.length = r ∧ Compute.classify k m l = .positive d xs}
        ((flagBudgets xs k m).min' h) := by
      have lo {l : Partitions} {d : ℕ} (a : Compute.classify k m l = .positive d xs) :
          (flagBudgets xs k m).min' h ≤ l.length := by
        obtain ⟨t,ht,le⟩ := candidate a
        exact (Finset.min'_le _ _ ht).trans le
      constructor
      · obtain ⟨_,l,d,len,a⟩ := (mem_budgets ..).mp (Finset.min'_mem _ h)
        exact ⟨l,d,le_antisymm len (lo a),a⟩
      rintro t ⟨l,d,rfl,a⟩
      exact lo a
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ p,fun hn => p.unique hn⟩
  next h =>
    refine iff_of_false (by simp) ?_
    intro hn
    obtain ⟨l,d,_,a⟩ := hn.1
    obtain ⟨t,ht,_⟩ := candidate a
    exact h ⟨t,ht⟩

/-- Count all labels, permitting empty partitions. -/
theorem labels_tail {xs : Levels} {k m b : ℕ} (h : leastLabels xs k m = some b) (t : ℕ) :
    (∃ (l : Partitions) (d : ℕ), l.length = t ∧ Compute.classify k m l = .positive d xs) ↔ b ≤ t := by
  have p := (leastLabels_spec ..).mp h
  refine ⟨fun q => p.2 q,fun ht => ?_⟩
  induction ht with
  | refl => exact p.1
  | step _ ih =>
    obtain ⟨l,d,len,a⟩ := ih
    have v := ((classify_positive ℚ ..).mp a).1
    have extra : ValidInput k m ([] :: l) := by
      refine ⟨fun z hz => ?_,by simpa using v.2⟩
      rcases List.mem_cons.mp hz with rfl | mem
      · simp
      exact v.1 _ mem
    exact ⟨[] :: l,d,by simp [len],(drop_empty extra rfl).symm.trans a⟩

theorem ambient_none (xs : Levels) : leastAmbient xs = none ↔ ¬allowed xs := by
  unfold leastAmbient
  split
  next h => exact iff_of_false (by simp) (fun ho => ho ((feasible ..).mp h))
  next h => exact iff_of_true rfl (fun ho => h ((feasible ..).mpr ho))

theorem labels_none (xs : Levels) (k m : ℕ) :
    leastLabels xs k m = none ↔ ¬ Occurs xs k m := by
  unfold leastLabels
  split
  next h =>
    obtain ⟨b,hb⟩ := h
    obtain ⟨_,l,d,_,a⟩ := (mem_budgets ..).mp hb
    exact iff_of_false (by simp) (fun ho => ho ⟨l,d,a⟩)
  next h =>
    refine iff_of_true rfl ?_
    rintro ⟨l,d,a⟩
    obtain ⟨t,ht,_⟩ := candidate a
    exact h ⟨t,ht⟩

#print axioms ambient_none
#print axioms labels_none
#print axioms leastLabels_spec
#print axioms labels_tail
#guard leastLabels [] 0 0 == some 0
#guard leastLabels [] 1 1 == some 1
#guard leastLabels [(2,1)] 0 1 == none
#guard leastLabels [(2,1)] 2 2 == some 4

#print axioms exact_search
#print axioms fits_iff
#print axioms ambient_tail
#print axioms exterior
#print axioms grid_spec
#print axioms leastAmbient_spec
#guard leastAmbient [] == some 0
#guard leastAmbient [(0,0)] == none
#guard leastAmbient [(2,1)] == some 4
#guard leastAmbient [(4,2),(2,1)] == some 12
#guard fits [(4,2)] 4 3 == false
#guard fits [(5,1)] 8 2
#guard search 0 0 [] == some []
#guard search 1 1 [(2,1)] == none

end RectangleSearch
