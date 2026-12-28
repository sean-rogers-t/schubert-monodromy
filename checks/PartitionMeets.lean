import ThreeGlobal.ExchangeTightTables
import checks.ClassificationStatement
import checks.ThreeGlobalRaw

/-!
# Intersections of all nonempty subsets of a tuple of four-planes

Use the independent column coordinates from ClassificationStatement. Each
entry gives the dimension of an intersection and all 32 dimensions obtained
by intersecting it further with the flag steps prescribed by the four rows
of each of the eight partitions. The same tuple must realize every entry
simultaneously.
-/

noncomputable section
namespace PartitionMeets

open Module ThreePlane.Frame ThreePlane.Profile ThreePlane.Compute
open ThreePlane.Exchange.Wreath.Local

abbrev Array4 := Fin 8 → Fin 4 → ℕ

def parts (u v : ℕ) : Array4 :=
  ![![2*u+v,0,0,0], ![2*u+v,0,0,0], ![v,v,v,0], ![v,v,v,0],
    ![u,0,0,0], ![u,0,0,0], ![u,0,0,0], ![u,0,0,0]]

theorem parts_eq (u v : ℕ) : parts u v = rows 4 (eight u v) := by
  funext i j
  rw [parts,two_mul]
  fin_cases i <;> fin_cases j <;> rfl

abbrev Selection (t : ℕ) := {S : Set (Fin t) // S.Nonempty}
abbrev Table (t : ℕ) := Selection t → ℕ × Array4

variable {K : Type} [Field K] {m t u v a b : ℕ}

private def record (K : Type) [Field K] (m : ℕ)
    (g : Fin 8 → Fin (4+m) → Fin (4+m) → ExplicitFlagAudit.E K (Fin 8) (4+m))
    (A : Array4) (f : Fin t → ExplicitFlagAudit.PL (K := K) m A g) : Table t :=
  fun S =>
    let W := ⨅ i : S.val, (f i.val).val
    (finrank (ExplicitFlagAudit.E K (Fin 8) (4+m)) W, fun i j =>
      finrank (ExplicitFlagAudit.E K (Fin 8) (4+m))
        ↥(W ⊓ Submodule.span (ExplicitFlagAudit.E K (Fin 8) (4+m))
          (g i '' {c : Fin (4+m) | c.val < m + (j.val+1) - A i j})))

/-- Actual four-planes over the algebraic closure of the generic flag field. -/
def ranks (K : Type) [Field K] (m : ℕ) (A : Array4)
    (f : Fin t → OrdinarySchubert.Planes K (4+m) m A) : Table t :=
  record K m (OrdinarySchubert.column K (Fin 8) (4+m)) A f

private def geometric (f : Fin t → EightPoints K m u v) : Table t :=
  record K m (fun i => ⇑(geometricCell K (Fin 8) (4+m) i)) (rows 4 (eight u v)) f

private theorem original (K : Type) [Field K] (m u v t : ℕ) :
    Set.range (ranks K m (parts u v) (t := t)) =
      Set.range (geometric (K := K) (m := m) (u := u) (v := v) (t := t)) := by
  rw [parts_eq]
  change Set.range (record K m (ExplicitFlagAudit.columns K (Fin 8) (4+m))
    (rows 4 (eight u v)) (t := t)) = _
  rw [ExplicitFlagAudit.columns_eq]
  rfl

/-- Repetition and order in a word never alter its intersection. -/
private theorem by_range (f : Fin t → EightPoints K m u v)
    (S : Selection t) {r : ℕ} (w : Fin (r+1) → Fin t) (h : Set.range w = S.val) :
    geometric f S = meetTable f r w := by
  have same : (⨅ i : S.val, (f i.val).val) = ⨅ j, (f (w j)).val := by
    refine le_antisymm (le_iInf fun j => ?_) (le_iInf fun i => ?_)
    · exact iInf_le _ (⟨w j,h ▸ Set.mem_range_self j⟩ : S.val)
    obtain ⟨j,e⟩ := (show i.val ∈ Set.range w from h.symm ▸ i.property)
    exact (iInf_le (fun k => (f (w k)).val) j).trans_eq (congrArg (fun z => (f z).val) e)
  unfold geometric record meetTable meetProfile ordinary
  dsimp only [Function.comp_apply]
  rw [same,inf_idem]
  rfl

private theorem as_word (S : Selection t) :
    ∃ w : Fin (t+1) → Fin t, Set.range w = S.val := by
  classical
  obtain ⟨x,hx⟩ := S.property
  let w : Fin (t+1) → Fin t := Fin.cons x (fun i => if i ∈ S.val then i else x)
  refine ⟨w,Set.ext fun i => ⟨?_,fun hi => ⟨i.succ,by simp [w,hi]⟩⟩⟩
  rintro ⟨j,rfl⟩
  cases j using Fin.cases with
  | zero => exact hx
  | succ j =>
    rw [show w j.succ = if j ∈ S.val then j else x from Fin.cons_succ ..]
    split
    · assumption
    exact hx

private theorem joint (f : Fin t → EightPoints K m u v) (g : Fin t → EightPoints K m a b) :
    geometric f = geometric g ↔ meetTable f = meetTable g := by
  constructor
  · intro h
    funext r w
    let S : Selection t := ⟨Set.range w,⟨w 0,0,rfl⟩⟩
    rw [← by_range f S w rfl,← by_range g S w rfl,h]
  intro h
  funext S
  obtain ⟨w,hw⟩ := as_word S
  rw [by_range f S w hw,by_range g S w hw,h]

private theorem ranges {X Y B D : Type} {f : X → B} {g : Y → B} {p : X → D} {q : Y → D}
    (same : ∀ x y, f x = g y ↔ p x = q y) :
    Set.range f = Set.range g ↔ Set.range p = Set.range q := by
  have rev (y x) : g y = f x ↔ q y = p x := by rw [eq_comm,same,eq_comm]
  simp only [Set.Subset.antisymm_iff,Set.range_subset_iff,Set.mem_range,same,rev]

/-- Equality is of sets of entire tables, with no multiplicity information. -/
def agree (K : Type) [Field K] (n L : ℕ) : Prop :=
  ∀ t ≤ L, Set.range (ranks K (4*n-2) (parts (n-1) n) (t := t)) =
    Set.range (ranks K (4*n-2) (parts n (n-1)) (t := t))

theorem sharp (K : Type) [Field K] [CharZero K] [IsAlgClosed K] {n : ℕ}
    (hn : 2 ≤ n) (L : ℕ) : agree K n L ↔ L ≤ n := by
  rw [← eight_meets K hn L]
  refine forall_congr' fun t => imp_congr_right fun _ => ?_
  rw [original,original]
  exact (ranges joint).trans Set.ext_iff

private theorem shorter {s : ℕ} (le : s ≤ t)
    (h : ∀ f : Fin t → EightPoints K m u v,
      ∃ g : Fin t → EightPoints K m a b, geometric g = geometric f) :
    ∀ f : Fin s → EightPoints K m u v,
      ∃ g : Fin s → EightPoints K m a b, geometric g = geometric f := by
  intro f
  by_cases z : s = 0
  · subst s
    refine ⟨Fin.elim0,funext fun S => ?_⟩
    obtain ⟨i,_⟩ := S.property
    exact i.elim0
  let pad : Fin t → Fin s := fun i => if h : i.val < s then ⟨i.val,h⟩ else ⟨0,by omega⟩
  have back (i : Fin s) : pad (Fin.castLE le i) = i := by simp [pad]
  obtain ⟨g,eq⟩ := h (f ∘ pad)
  refine ⟨g ∘ Fin.castLE le,(joint _ _).mpr ?_⟩
  funext r w
  have pull := congrFun (congrFun ((joint _ _).mp eq) r) (Fin.castLE le ∘ w)
  change meetProfile ((g ∘ Fin.castLE le) ∘ w) =
    meetProfile ((f ∘ pad) ∘ Fin.castLE le ∘ w) at pull
  rw [show (f ∘ pad) ∘ Fin.castLE le ∘ w = f ∘ w by funext i; simp [back]] at pull
  exact pull

/-- Even a single tuple size has the sharp threshold. Shorter tuples can
be padded by repeating one position, with the empty tuple handled separately. -/
theorem exact_size (K : Type) [Field K] [CharZero K] [IsAlgClosed K] {n : ℕ}
    (hn : 2 ≤ n) (t : ℕ) :
    Set.range (ranks K (4*n-2) (parts (n-1) n) (t := t)) =
      Set.range (ranks K (4*n-2) (parts n (n-1)) (t := t)) ↔ t ≤ n := by
  refine ⟨fun h => (sharp K hn t).mp (fun s le => ?_),
    fun le => (sharp K hn t).mpr le t le_rfl⟩
  rw [original,original] at h ⊢
  simp only [Set.Subset.antisymm_iff,Set.range_subset_iff,Set.mem_range] at h ⊢
  exact ⟨shorter le h.1,shorter le h.2⟩

/-- Equal row indices need not mean equal absolute flag steps. -/
example {n : ℕ} (h : 2 ≤ n) :
    4*n-2+1 - parts (n-1) n 0 0 = n+1 ∧ 4*n-2+1 - parts n (n-1) 0 0 = n := by
  change 4*n-2+1 - (2*(n-1)+n) = n+1 ∧ 4*n-2+1 - (2*n+(n-1)) = n
  omega

example (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    agree K 2 0 ∧ agree K 2 2 ∧ ¬agree K 2 3 := by
  simp [sharp K (show 2 ≤ 2 by decide)]

def middle : Array4 :=
  ![![1,1,1,2],![1,1,1,2],![0,0,1,2],![0,0,1,2],
    ![0,0,1,2],![0,0,1,2],![0,0,1,2],![0,0,1,2]]

private theorem middle_eq : (eightEntry 2).2 = middle := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide

/-- A pair meeting in a two-plane determines the actual intersection of a
family exactly when no member is disjoint from the first plane of the pair.
No hypothesis on the ranks at the marked flag steps is required here. -/
theorem common_plane [CharZero K] [IsAlgClosed K] {T : Type} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hm : m = 2*(u+v)) (f : T → EightPoints K m u v) (x y : T)
    (h : finrank (AlgebraicClosure (CellField K (Fin 8) (4+m)))
      ↥((f x).val ⊓ (f y).val) = 2) :
    (⨅ i, (f i).val) = (f x).val ⊓ (f y).val ↔
      ∀ i, (f x).val ⊓ (f i).val ≠ ⊥ := by
  constructor
  · intro same i dis
    have e : (f x).val ⊓ (f y).val = ⊥ := by
      rw [← same]
      exact eq_bot_iff.mpr ((le_inf (iInf_le _ x) (iInf_le _ i)).trans_eq dis)
    rw [Submodule.finrank_eq_zero.mpr e] at h
    contradiction
  intro meets
  exact eight_meet_family hu hv hm (eight_lines hu hv hm) f x y h fun i =>
    (eight_ranks hu hv hm (f x) (f i)).resolve_left
      (fun z => meets i (Submodule.finrank_eq_zero.mp z))

/-- Every actual intersection in a nonempty selection has one of these
three explicit records, including when the selected planes repeat. -/
theorem values [CharZero K] [IsAlgClosed K] (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hm : m = 2*(u+v)) (f : Fin t → OrdinarySchubert.Planes K (4+m) m (parts u v))
    (S : Selection t) :
    let entry := ranks K m (parts u v) f S
    entry = (0,fun _ _ => 0) ∨ entry = (2,middle) ∨ entry = (4,fun _ j => j.val+1) := by
  have hit := Set.mem_range_self (f := ranks K m (parts u v)) f
  rw [original] at hit
  obtain ⟨g,hg⟩ := hit
  obtain ⟨w,hw⟩ := as_word S
  dsimp only
  rw [← hg,by_range g S w hw,meetTable]
  obtain ⟨y,eq,_⟩ := meetProfile_least hu hv hm (g ∘ w) 0
  rw [eq]
  rcases eight_ranks hu hv hm ((g ∘ w) 0) ((g ∘ w) y) with h|h|h
  · rw [h]
    exact .inl rfl
  · rw [h]
    exact .inr (.inl (Prod.ext rfl middle_eq))
  rw [← h,eight_self hu hv hm]
  exact .inr (.inr rfl)

#print axioms two_jumps
#print axioms eight_meet_family
#print axioms meetProfile_least
#print axioms table_iff
#print axioms eight_meets
#print axioms sharp
#print axioms exact_size
#print axioms common_plane
#print axioms values

end PartitionMeets
