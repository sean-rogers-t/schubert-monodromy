module

public import ThreePlane.Adapted

/-!
# Relative pivot cost and the boundary of the incidence

For `j : Fin k` the prescribed intersection dimension is `j.val + 1`.
Flag steps are indexed by natural numbers starting at zero. The complete
flag convention repeats the full space beyond its last step.
-/

@[expose] public section

namespace ThreePlane

open Module

variable {k m : ℕ} {p q : Fin k → ℕ}

/-- Relative pivot displacement. For incidence flags, the actual pivots `q` are
bounded above by the prescribed pivots `p`. -/
def pivotCost (p q : Fin k → ℕ) : ℕ := ∑ j, (p j - q j)

/-- If a later pivot has already appeared at step `p i`, two distinct
summands in the relative cost are positive. -/
theorem pivotCost_ge_two_of_later (hp : StrictMono p) (hq : StrictMono q)
    {i j : Fin k} (hij : i < j) (hlate : q j ≤ p i) : 2 ≤ pivotCost p q := by
  have hi := hq hij
  have hj := hp hij
  calc
    2 ≤ (p i - q i) + (p j - q j) := by omega
    _ = ∑ a ∈ ({i, j} : Finset (Fin k)), (p a - q a) := by rw [Finset.sum_pair hij.ne]
    _ ≤ pivotCost p q := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- The number of actual pivots visible at a flag step. -/
def pivotRank (q : Fin k → ℕ) (t : ℕ) : ℕ := (Finset.univ.filter fun i ↦ q i ≤ t).card

/-- A relative cost of zero or one gives exact rank at every prescribed step. -/
theorem pivotRank_eq_of_cost_le_one (hp : StrictMono p) (hq : StrictMono q)
    (hinc : q ≤ p) (hcost : pivotCost p q ≤ 1) (j : Fin k) :
    pivotRank q (p j) = j.val + 1 := by
  have heq : (Finset.univ.filter fun i ↦ q i ≤ p j) = Finset.Iic j := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
    constructor
    · intro hi
      by_contra! hij
      have := pivotCost_ge_two_of_later hp hq hij hi
      omega
    · intro hij
      exact (hq.monotone hij).trans (hinc j)
  rw [pivotRank, heq, Fin.card_Iic]

/-- The same lower bound phrased for an intersection-rank function `R`.
The hypothesis `hact` identifies its actual jumps. -/
theorem pivotCost_ge_two_of_jump {R : ℕ → ℕ} (hp : StrictMono p) (hq : StrictMono q)
    (hbound : ∀ t, R t ≤ k) (hact : ∀ i t, q i ≤ t ↔ i.val + 1 ≤ R t)
    {j : Fin k} (hjump : j.val + 1 < R (p j)) : 2 ≤ pivotCost p q := by
  let i : Fin k := ⟨j.val + 1, hjump.trans_le (hbound _)⟩
  have hji : j < i := Nat.lt_succ_self _
  exact pivotCost_ge_two_of_later hp hq hji ((hact i _).mpr hjump)

/-- The prescribed pivots of a partition with rows `a` in a rectangle of width `m`. -/
def prescribedPivots (m : ℕ) (a : Fin k → ℕ) (j : Fin k) : ℕ := m + (j.val + 1) - a j

theorem prescribedPivots_strictMono {a : Fin k → ℕ} (ha : Antitone a)
    (ham : ∀ j, a j ≤ m) : StrictMono (prescribedPivots m a) := by
  intro i j hij
  have hanti := ha hij.le
  have hfit := ham i
  unfold prescribedPivots
  omega

section Intersections

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {H : Submodule F V} {G : ℕ → Submodule F V}

/-- Intersection rank at a single flag step. -/
noncomputable def intersectionRank (H : Submodule F V) (G : ℕ → Submodule F V) (t : ℕ) :
    ℕ := finrank F (H ⊓ G t : Submodule F V)

theorem intersectionRank_mono (H : Submodule F V) (hG : Monotone G) :
    Monotone (intersectionRank H G) :=
  fun _ _ hij ↦ Submodule.finrank_mono (inf_le_inf_left H (hG hij))

theorem intersectionRank_le (hH : finrank F H = k) (G : ℕ → Submodule F V) (t : ℕ) :
    intersectionRank H G t ≤ k :=
  (Submodule.finrank_mono (show H ⊓ G t ≤ H from inf_le_left)).trans_eq hH

/-- Intersection with a flag growing by at most one at each step obeys the same bound. -/
theorem intersectionRank_succ_le (H : Submodule F V) (hG : Monotone G)
    (hstep : ∀ t, finrank F (G (t + 1)) ≤ finrank F (G t) + 1) (t : ℕ) :
    intersectionRank H G (t + 1) ≤ intersectionRank H G t + 1 := by
  have h₀ := Submodule.finrank_sup_add_finrank_inf_eq H (G t)
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq H (G (t + 1))
  have h₂ := Submodule.finrank_mono (sup_le_sup_left (hG (show t ≤ t + 1 from Nat.le_succ t)) H)
  have h₃ := hstep t
  unfold intersectionRank
  omega

/-- The first flag step where the required rank is attained. Existence is supplied
by the prescribed Schubert inequality itself. -/
noncomputable def actualPivots (H : Submodule F V) (G : ℕ → Submodule F V)
    (p : Fin k → ℕ) (hinc : ∀ j, j.val + 1 ≤ intersectionRank H G (p j)) (j : Fin k) :
    ℕ := Nat.find (show ∃ t, j.val + 1 ≤ intersectionRank H G t from ⟨p j, hinc j⟩)

variable (hinc : ∀ j, j.val + 1 ≤ intersectionRank H G (p j))

omit [FiniteDimensional F V] in
theorem actualPivots_le : actualPivots H G p hinc ≤ p := fun j ↦ Nat.find_min' _ (hinc j)

theorem actualPivots_le_iff (hG : Monotone G) (j : Fin k) (t : ℕ) :
    actualPivots H G p hinc j ≤ t ↔ j.val + 1 ≤ intersectionRank H G t := by
  have hex : ∃ n, j.val + 1 ≤ intersectionRank H G n := ⟨p j, hinc j⟩
  constructor
  · intro h
    exact (Nat.find_spec hex).trans (intersectionRank_mono H hG h)
  · exact Nat.find_min' hex

/-- Counting the derived pivots recovers the intersection rank at every step. -/
theorem pivotRank_actualPivots (hH : finrank F H = k) (hG : Monotone G) (t : ℕ) :
    pivotRank (actualPivots H G p hinc) t = intersectionRank H G t := by
  have hbound := intersectionRank_le hH G t
  by_cases hz : intersectionRank H G t = 0
  · simp [pivotRank, actualPivots_le_iff hinc hG, hz]
  let j : Fin k := ⟨intersectionRank H G t - 1, by omega⟩
  have hj : j.val + 1 = intersectionRank H G t := by
    change intersectionRank H G t - 1 + 1 = intersectionRank H G t
    omega
  have heq : (Finset.univ.filter fun i ↦ actualPivots H G p hinc i ≤ t) = Finset.Iic j := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic,
      actualPivots_le_iff hinc hG]
    omega
  rw [pivotRank, heq, Fin.card_Iic, hj]

theorem actualPivots_strictMono (hG : Monotone G) (hzero : G 0 = ⊥)
    (hstep : ∀ t, finrank F (G (t + 1)) ≤ finrank F (G t) + 1) :
    StrictMono (actualPivots H G p hinc) := by
  intro i j hij
  have hj : j.val + 1 ≤ intersectionRank H G (actualPivots H G p hinc j) :=
    (actualPivots_le_iff hinc hG j _).mp le_rfl
  have hn : actualPivots H G p hinc j ≠ 0 := by
    intro hz
    rw [hz, intersectionRank, hzero, inf_bot_eq, finrank_bot] at hj
    omega
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [ht, Nat.succ_eq_add_one] at hj ⊢
  have h := intersectionRank_succ_le H hG hstep t
  exact Nat.lt_succ_of_le ((actualPivots_le_iff hinc hG i t).mpr (by omega))

/-- A jump above the prescribed rank for actual subspaces costs at least two. -/
theorem actual_cost_ge_two_of_jump (hH : finrank F H = k) (hG : Monotone G)
    (hzero : G 0 = ⊥) (hstep : ∀ t, finrank F (G (t + 1)) ≤ finrank F (G t) + 1)
    (hp : StrictMono p) {j : Fin k} (hjump : j.val + 1 < intersectionRank H G (p j)) :
    2 ≤ pivotCost p (actualPivots H G p hinc) :=
  pivotCost_ge_two_of_jump hp (actualPivots_strictMono hinc hG hzero hstep)
    (intersectionRank_le hH G) (actualPivots_le_iff hinc hG) hjump

/-- Exact ranks for actual subspaces, including every one-box boundary. -/
theorem intersectionRank_eq_of_cost_le_one (hH : finrank F H = k) (hG : Monotone G)
    (hzero : G 0 = ⊥) (hstep : ∀ t, finrank F (G (t + 1)) ≤ finrank F (G t) + 1)
    (hp : StrictMono p) (hcost : pivotCost p (actualPivots H G p hinc) ≤ 1) (j : Fin k) :
    intersectionRank H G (p j) = j.val + 1 := by
  refine le_antisymm ?_ (hinc j)
  by_contra! hj
  have := actual_cost_ge_two_of_jump hinc hH hG hzero hstep hp hj
  omega

/-- The ambient span of the rank-one blocks attached to the prescribed steps. -/
noncomputable def flagRowSpan (H : Submodule F V) (G : ℕ → Submodule F V) (p : Fin k → ℕ) :
    Submodule F (V →ₗ[F] V) :=
  rowSpan (fun j ↦ H ⊓ G (p j)) (fun j ↦ (H ⊔ G (p j)).dualAnnihilator)

/-- With exact ranks, the dual rows have dimensions given by the partition. -/
theorem finrank_flag_dual_row {a : Fin k → ℕ} (ham : ∀ j, a j ≤ m)
    (hn : finrank F V = k + m) (hH : finrank F H = k)
    (hdim : ∀ t, finrank F (G t) = min t (k + m))
    (hexact : ∀ j, intersectionRank H G (prescribedPivots m a j) = j.val + 1)
    (j : Fin k) :
    finrank F (H ⊔ G (prescribedPivots m a j) : Submodule F V).dualAnnihilator = a j := by
  have h₀ := Submodule.finrank_sup_add_finrank_inf_eq H (G (prescribedPivots m a j))
  have h₁ := Subspace.finrank_add_finrank_dualAnnihilator_eq (H ⊔ G (prescribedPivots m a j))
  have h₂ := hexact j
  have h₃ := ham j
  rw [hdim] at h₀
  unfold intersectionRank at h₂
  unfold prescribedPivots at *
  omega

/-- A complete flag satisfying the Schubert inequalities has the expected row-span
dimension at every point of relative pivot cost at most one. -/
theorem finrank_flagRowSpan_of_cost_le_one {a : Fin k → ℕ}
    (ha : Antitone a) (ham : ∀ j, a j ≤ m)
    (hn : finrank F V = k + m) (hH : finrank F H = k) (hG : Monotone G)
    (hdim : ∀ t, finrank F (G t) = min t (k + m))
    (hsch : ∀ j, j.val + 1 ≤ intersectionRank H G (prescribedPivots m a j))
    (hcost : pivotCost (prescribedPivots m a)
      (actualPivots H G (prescribedPivots m a) hsch) ≤ 1) :
    finrank F (flagRowSpan H G (prescribedPivots m a)) = ∑ j, a j := by
  have hzero : G 0 = ⊥ := Submodule.finrank_eq_zero.mp (by rw [hdim, Nat.zero_min])
  have hstep : ∀ t, finrank F (G (t + 1)) ≤ finrank F (G t) + 1 := by
    intro t
    rw [hdim, hdim]
    omega
  have hp := prescribedPivots_strictMono ha ham
  have hr := intersectionRank_eq_of_cost_le_one hsch hH hG hzero hstep hp hcost
  have hK : Monotone (fun j ↦ H ⊓ G (prescribedPivots m a j)) :=
    fun _ _ hij ↦ inf_le_inf_left H (hG (hp.monotone hij))
  have hD : Antitone (fun j ↦ (H ⊔ G (prescribedPivots m a j)).dualAnnihilator) :=
    fun _ _ hij ↦ Submodule.dualAnnihilator_anti (sup_le_sup_left (hG (hp.monotone hij)) H)
  unfold flagRowSpan
  rw [finrank_rowSpan hK hr hD]
  exact Finset.sum_congr rfl fun j _ ↦ finrank_flag_dual_row ham hn hH hdim hr j

/-- A total pivot cost at most one bounds each input separately. The left side
sums dimensions of separate conormals, allowing dependencies between inputs. -/
theorem total_finrank_flagRowSpan_of_cost_le_one {ι : Type*} [Fintype ι]
    {a : ι → Fin k → ℕ} {G : ι → ℕ → Submodule F V}
    (ha : ∀ i, Antitone (a i)) (ham : ∀ i j, a i j ≤ m)
    (hn : finrank F V = k + m) (hH : finrank F H = k) (hG : ∀ i, Monotone (G i))
    (hdim : ∀ i t, finrank F (G i t) = min t (k + m))
    (hsch : ∀ i j, j.val + 1 ≤ intersectionRank H (G i) (prescribedPivots m (a i) j))
    (hcost : (∑ i, pivotCost (prescribedPivots m (a i))
      (actualPivots H (G i) (prescribedPivots m (a i)) (hsch i))) ≤ 1) :
    (∑ i, finrank F (flagRowSpan H (G i) (prescribedPivots m (a i)))) = ∑ i, ∑ j, a i j := by
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  apply finrank_flagRowSpan_of_cost_le_one (ha i) (ham i) hn hH (hG i) (hdim i) (hsch i)
  exact (Finset.single_le_sum_of_canonicallyOrdered hi).trans hcost

end Intersections

end ThreePlane
