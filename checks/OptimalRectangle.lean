import ThreeGlobal.ExchangeResolventAction

/-!
# How small can the smaller side of the rectangle be?

A consumer of the partition classifier, the four-rectangle
construction, the profile bound and the polynomial theorem.
-/

namespace OptimalRectangle

open ThreePlane ThreePlane.Compute ThreePlane.Exchange.Wreath
open ThreePlane.Exchange.Algorithm.Extension

def height (xs : Levels) := 2 * (xs.map Prod.snd).sum
def width (xs : Levels) := 2 * (xs.map fun a => a.1-a.2).sum

def allowed (xs : Levels) := ∀ a ∈ xs, 1 ≤ a.2 ∧ 2*a.2 ≤ a.1

/-- An arbitrary full rectangle supplies the single base point. -/
def fill (a b : ℕ) (xs : Levels) : ℕ × ℕ × Partitions :=
  xs.foldl grow (a,b,[List.replicate a b])

theorem base (a b : ℕ) : Compute.classify a b [List.replicate a b] = .positive 1 [] := by
  have v : ValidInput a b [List.replicate a b] := by
    simp [ValidInput,List.pairwise_replicate,List.mem_replicate,List.sum_replicate]
  apply oppositeProbe_sound
  unfold oppositeProbe
  rw [(validate_iff_validInput ..).mpr v]
  have ok : Compute.Opposite.Fits b (rows a [List.replicate a b]) := by
    intro i j ne
    exact (ne (Subsingleton.elim (α := Fin 1) i j)).elim
  have few : (Compute.Opposite.support (rows a [List.replicate a b])).card ≤ 2 :=
    (Finset.card_le_univ _).trans (by simp)
  exact (ite_eq_left ok).trans (ite_eq_left few)

/-- Raw orientations need not use the shorter side at each level. -/
def sides (xs : Levels) := ∀ a ∈ xs, 1 ≤ a.2 ∧ a.2 < a.1

def normalize (xs : Levels) : Levels :=
  xs.map fun a => (a.1, min a.2 (a.1-a.2))

theorem oriented_spec (a b : ℕ) (xs : Levels) (valid : sides xs) :
    let p := fill a b xs
    p.1 = a + height xs ∧ p.2.1 = b + width xs ∧ p.2.2.length = 4*xs.length+1 ∧
    Compute.classify p.1 p.2.1 p.2.2 = .positive (towerDegree (normalize xs)) (normalize xs) := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨rfl,rfl,rfl,base a b⟩
  | append_singleton xs t ih =>
    obtain ⟨N,j⟩ := t
    have good : sides xs := fun z hz => valid z (List.mem_append_left _ hz)
    have pair : 1 ≤ j ∧ j < N := valid (N,j) (by simp)
    have prev := ih good
    dsimp only at prev
    obtain ⟨hk,hm,hl,h⟩ := prev
    have step := classify_added h pair.1 (show 1 ≤ N-j by omega)
    rw [Nat.add_sub_of_le (by omega : j ≤ N)] at step
    have e : fill a b (xs ++ [(N,j)]) = grow (fill a b xs) (N,j) := by
      simp [fill]
    rw [e]
    simp only [grow,added,height,width,List.length_cons,List.length_append,List.length_nil,
      List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil]
    unfold height at hk
    unfold width at hm
    refine ⟨?_,?_,?_,?_⟩
    · rw [hk]
      omega
    · rw [hm]
      omega
    · rw [hl]
      omega
    simpa only [normalize,added,towerDegree,List.map_append,List.map_cons,List.map_nil,
      List.prod_append,List.prod_cons,List.prod_nil,mul_one] using step

theorem fill_spec (a b : ℕ) (xs : Levels) (valid : allowed xs) :
    let p := fill a b xs
    p.1 = a + height xs ∧ p.2.1 = b + width xs ∧ p.2.2.length = 4*xs.length+1 ∧
    Compute.classify p.1 p.2.1 p.2.2 = .positive (towerDegree xs) xs := by
  have raw : sides xs := by
    intro z hz
    have := valid z hz
    omega
  have fix : normalize xs = xs := by
    have eq : normalize xs = xs.map id := by
      apply List.map_congr_left
      intro z hz
      have := valid z hz
      exact Prod.ext rfl (min_eq_left (by omega : z.2 ≤ z.1-z.2))
    exact eq.trans (List.map_id ..)
  simpa only [fix] using oriented_spec a b xs raw

/-- Independent orientation choices give a union of sufficient regions. -/
theorem oriented (xs : Levels) (h : sides xs) {k m : ℕ}
    (hk : height xs ≤ k) (hm : width xs ≤ m) :
    ∃ l : Partitions, l.length = 4 * xs.length + 1 ∧
      Compute.classify k m l = .positive (towerDegree (normalize xs)) (normalize xs) := by
  obtain ⟨e,f,len,ans⟩ := oriented_spec (k-height xs) (m-width xs) xs h
  rw [Nat.sub_add_cancel hk] at e
  rw [Nat.sub_add_cancel hm] at f
  rw [e,f] at ans
  exact ⟨_,len,ans⟩

theorem necessary {k m d : ℕ} {l : Partitions} {xs : Levels}
    (h : Compute.classify k m l = .positive d xs) :
    allowed xs ∧ height xs ≤ min k m ∧
      (l.length ≤ 3 → 3 * (xs.map Prod.snd).sum ≤ min k m) := by
  obtain ⟨v,_,_,g,_⟩ := (classify_positive ℚ ..).mp h
  obtain ⟨two,three⟩ := g.profile_bound ((validInput_iff ..).mp v).2
  rw [Fintype.card_fin] at three
  exact ⟨(classify_parameters h).2,two,three⟩

theorem width_ge (xs : Levels) (h : allowed xs) : height xs ≤ width xs := by
  induction xs with
  | nil => exact le_rfl
  | cons t xs ih =>
    have head := h t List.mem_cons_self
    have tail := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    unfold height width at *
    simp only [List.map_cons,List.sum_cons]
    omega

/-- The exact set of attainable smaller side lengths, allowing
the other side and the number of labels to vary. -/
theorem rank_spectrum (xs : Levels) (r : ℕ) :
    (∃ k m l d, min k m = r ∧ Compute.classify k m l = .positive d xs) ↔
      allowed xs ∧ height xs ≤ r := by
  constructor
  · rintro ⟨k,m,l,d,rfl,h⟩
    exact ⟨(necessary h).1,(necessary h).2.1⟩
  rintro ⟨ok,hr⟩
  obtain ⟨hk,hm,_,h⟩ := fill_spec (r-height xs) (r-height xs) xs ok
  exact ⟨_,_,_,_,by rw [hk,hm]; have := width_ge xs ok; omega,h⟩

/-- A whole quadrant of rectangles realizes each ordered tower. -/
theorem sufficient (xs : Levels) (h : allowed xs) {k m : ℕ}
    (hk : height xs ≤ k) (hm : width xs ≤ m) :
    ∃ l : Partitions, l.length = 4 * xs.length + 1 ∧
      Compute.classify k m l = .positive (towerDegree xs) xs := by
  obtain ⟨e,f,len,ans⟩ := fill_spec (k-height xs) (m-width xs) xs h
  rw [Nat.sub_add_cancel hk] at e
  rw [Nat.sub_add_cancel hm] at f
  rw [e,f] at ans
  exact ⟨_,len,ans⟩

theorem balanced_width {xs : Levels} (mid : ∀ a ∈ xs, a.1 = 2*a.2) :
    width xs = height xs := by
  have e : (xs.map fun a => a.1-a.2) = xs.map Prod.snd := by
    apply List.map_congr_left
    intro a ha
    have := mid a ha
    omega
  rw [width,height,e]

/-- For stacks of middle layers the smaller side alone decides
realizability on a specified rectangle, including all binary stacks. -/
theorem balanced_spectrum (xs : Levels) (mid : ∀ a ∈ xs, a.1 = 2*a.2) (k m : ℕ) :
    (∃ l d, Compute.classify k m l = .positive d xs) ↔
      allowed xs ∧ height xs ≤ min k m := by
  constructor
  · rintro ⟨l,d,h⟩
    exact ⟨(necessary h).1,(necessary h).2.1⟩
  rintro ⟨ok,r⟩
  obtain ⟨l,_,h⟩ := sufficient xs ok (r.trans (min_le_left ..))
    ((balanced_width mid).trans_le (r.trans (min_le_right ..)))
  exact ⟨l,_,h⟩

theorem levels_le (xs : Levels) (h : allowed xs) : 2 * xs.length ≤ height xs := by
  induction xs with
  | nil => exact le_rfl
  | cons t xs ih =>
    have head := h t List.mem_cons_self
    have tail := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    unfold height at *
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

/-- Exact spectrum of tower lengths on a fixed Grassmannian. -/
theorem length_spectrum (k m t : ℕ) :
    (∃ l d xs, Compute.classify k m l = .positive d xs ∧ xs.length = t) ↔
      t ≤ min k m / 2 := by
  constructor
  · rintro ⟨l,d,xs,h,rfl⟩
    have p := necessary h
    have := (levels_le xs p.1).trans p.2.1
    omega
  intro ht
  let xs : Levels := List.replicate t (2,1)
  have mid : ∀ a ∈ xs, a.1 = 2*a.2 := by simp [xs,List.mem_replicate]
  have ok : allowed xs := by simp [allowed,xs,List.mem_replicate]
  have hh : height xs ≤ min k m := by
    simp only [height,xs,List.map_replicate,List.sum_replicate,smul_eq_mul,mul_one]
    omega
  obtain ⟨l,d,ans⟩ := (balanced_spectrum xs mid k m).mpr ⟨ok,hh⟩
  exact ⟨_,_,xs,ans,List.length_replicate⟩

/-- Exact ambient dimensions for a prescribed balanced action. -/
theorem balanced_ambient (xs : Levels) (mid : ∀ a ∈ xs, a.1 = 2*a.2) (n : ℕ) :
    (∃ k m l d, k+m=n ∧ Compute.classify k m l = .positive d xs) ↔
      allowed xs ∧ 2*height xs ≤ n := by
  constructor
  · rintro ⟨k,m,l,d,rfl,ans⟩
    obtain ⟨ok,h,_⟩ := necessary ans
    exact ⟨ok,by omega⟩
  rintro ⟨ok,h⟩
  obtain ⟨l,d,ans⟩ := (balanced_spectrum xs mid (height xs) (n-height xs)).mpr ⟨ok,by omega⟩
  exact ⟨_,_,_,_,by omega,ans⟩

/-- Exact ambient dimensions for a prescribed tower length. -/
theorem ambient_lengths (n t : ℕ) :
    (∃ k m l d xs, k+m=n ∧ Compute.classify k m l = .positive d xs ∧ xs.length = t) ↔
      4*t ≤ n := by
  constructor
  · rintro ⟨k,m,l,d,xs,rfl,ans,len⟩
    have := (length_spectrum k m t).mp ⟨l,d,xs,ans,len⟩
    omega
  intro bound
  obtain ⟨l,d,xs,ans,len⟩ := (length_spectrum (2*t) (n-2*t) t).mpr (by omega)
  exact ⟨_,_,_,_,_,by omega,ans,len⟩

/-- For two natural S₅ levels, orient one in each direction. -/
theorem mixed_example : ∃ l : Partitions, l.length = 9 ∧
    Compute.classify 10 10 l = .positive 25 [(5,1),(5,1)] := by
  exact oriented [(5,1),(5,4)] (by simp [sides]) (by decide) (by decide)

/-- At a positive minimum a realization cannot have only three labels. -/
theorem labels {k m d : ℕ} {l : Partitions} {xs : Levels}
    (h : Compute.classify k m l = .positive d xs)
    (optimal : min k m = height xs) (nonempty : xs ≠ []) : 4 ≤ l.length := by
  obtain ⟨ok,_,three⟩ := necessary h
  have := levels_le xs ok
  have pos := List.length_pos_iff.mpr nonempty
  unfold height at *
  omega

theorem realizes (xs : Levels) (h : allowed xs) (a b : ℕ) :
    let p := fill a b xs
    ∃ v : ValidInput p.1 p.2.1 p.2.2, ∀ (K : Type) [Field K] [CharZero K],
      Irreducible (Resolvent.overFlags K (p.1+p.2.1) p.2.1 (rows p.1 p.2.2)) ∧
      (Resolvent.overFlags K (p.1+p.2.1) p.2.1 (rows p.1 p.2.2)).natDegree = towerDegree xs ∧
      Tower (Resolvent.rootAction K ((validInput_iff ..).mp v).2) xs := by
  have ans := (fill_spec a b xs h).2.2.2
  have v := ((classify_positive ℚ ..).mp ans).1
  exact ⟨v,fun K _ _ => (Resolvent.positive K v _ _).mp ans⟩

#print axioms oriented
#print axioms balanced_ambient
#print axioms ambient_lengths
#print axioms mixed_example
#print axioms rank_spectrum
#print axioms balanced_spectrum
#print axioms length_spectrum
#print axioms labels
#print axioms realizes

end OptimalRectangle
