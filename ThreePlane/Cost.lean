module

public import ThreePlane.JointRank

/-!
# Recovering pivot cost from the actual joint dimension

At the actual jumps the intersection ranks are exact for every solution.
Each dual row contributes the prescribed row length plus the displacement
of its pivot. This gives the cost before any estimate on the prescribed
intersection ranks is used.
-/

@[expose] public section

namespace ThreePlane

open Module

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {k m : ℕ} {H : Submodule F V}

/-- A strictly increasing list of actual pivot positions has exact rank at
its own steps. This counting argument requires no pivot cost bound. -/
theorem intersectionRank_at_actualPivots {G : ℕ → Submodule F V} {p : Fin k → ℕ}
    (hinc : ∀ j, j.val + 1 ≤ intersectionRank H G (p j))
    (hH : finrank F H = k) (hG : Monotone G) (hq : StrictMono (actualPivots H G p hinc))
    (j : Fin k) : intersectionRank H G (actualPivots H G p hinc j) = j.val + 1 := by
  let q := actualPivots H G p hinc
  have heq : (Finset.univ.filter fun i ↦ q i ≤ q j) = Finset.Iic j := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
    exact hq.le_iff_le
  rw [← pivotRank_actualPivots hinc hH hG]
  change pivotRank q (q j) = j.val + 1
  rw [pivotRank, heq, Fin.card_Iic]

/-- Imposing the constraints at the actual pivots is equivalent to imposing
them at every flag step. For a nonzero intersection of dimension `d`, use
the first step where the rank reached `d`. This needs no bound on the cost. -/
theorem joint_actual_eq_all_steps {G : ι → ℕ → Submodule F V} {p : ι → Fin k → ℕ}
    (hH : finrank F H = k) (hG : ∀ i, Monotone (G i))
    (hinc : ∀ i j, j.val + 1 ≤ intersectionRank H (G i) (p i j)) :
    joint H (fun i j ↦ G i (actualPivots H (G i) (p i) (hinc i) j)) = joint H G := by
  apply le_antisymm
  · intro z hz i t x hx
    let d := intersectionRank H (G i) t
    have hd : d ≤ k := intersectionRank_le hH (G i) t
    by_cases hd0 : d = 0
    · have hb : H ⊓ G i t = ⊥ := Submodule.finrank_eq_zero.mp hd0
      have hx0 : x = 0 := (Submodule.mem_bot F).mp (hb ▸ hx)
      rw [hx0, map_zero]
      exact (H ⊔ G i t).zero_mem
    let j : Fin k := ⟨d - 1, by omega⟩
    have hj : j.val + 1 = d := by
      change d - 1 + 1 = d
      omega
    let q := actualPivots H (G i) (p i) (hinc i)
    have ht : q j ≤ t := (actualPivots_le_iff (hinc i) (hG i) j t).mpr hj.le
    have hr : j.val + 1 ≤ intersectionRank H (G i) (q j) :=
      (actualPivots_le_iff (hinc i) (hG i) j _).mp le_rfl
    have heq : H ⊓ G i (q j) = H ⊓ G i t :=
      Submodule.eq_of_le_of_finrank_le (inf_le_inf_left H (hG i ht)) (hj.ge.trans hr)
    exact sup_le_sup_left (hG i ht) H (hz i j x (heq.ge hx))
  · exact fun _ hz i j ↦ hz i _

variable [Fintype ι] {a : ι → Fin k → ℕ} {G : ι → ℕ → Submodule F V}

/-- The codimension of the joint space at the actual pivots is the total
row area plus the total pivot cost, with no genericity or cost assumption. -/
theorem finrank_joint_actual_add_cost (ham : ∀ i j, a i j ≤ m)
    (hn : finrank F V = k + m) (hH : finrank F H = k) (hG : ∀ i, Monotone (G i))
    (hdim : ∀ i t, finrank F (G i t) = min t (k + m))
    (hsch : ∀ i j, j.val + 1 ≤ intersectionRank H (G i) (prescribedPivots m (a i) j)) :
    finrank F (joint H (fun i j ↦ G i
      (actualPivots H (G i) (prescribedPivots m (a i)) (hsch i) j))) +
      (∑ i, ∑ j, a i j) + (∑ i, pivotCost (prescribedPivots m (a i))
        (actualPivots H (G i) (prescribedPivots m (a i)) (hsch i))) =
      finrank F (End F V × (ι → End F V)) := by
  let q := fun i ↦ actualPivots H (G i) (prescribedPivots m (a i)) (hsch i)
  let U := fun i j ↦ G i (q i j)
  have hq (i : ι) : StrictMono (q i) := by
    apply actualPivots_strictMono (hsch i) (hG i)
    · exact Submodule.finrank_eq_zero.mp (by rw [hdim, Nat.zero_min])
    · intro t
      rw [hdim, hdim]
      omega
  have hU (i : ι) : Monotone (U i) := (hG i).comp (hq i).monotone
  have hK (i : ι) (j : Fin k) : finrank F (H ⊓ U i j : Submodule F V) = j.val + 1 :=
    intersectionRank_at_actualPivots (hsch i) hH (hG i) (hq i) j
  have hrow (i : ι) (j : Fin k) :
      finrank F (H ⊔ U i j : Submodule F V).dualAnnihilator =
        a i j + (prescribedPivots m (a i) j - q i j) := by
    have hle : q i j ≤ prescribedPivots m (a i) j := actualPivots_le (hsch i) j
    have h₀ := Submodule.finrank_sup_add_finrank_inf_eq H (U i j)
    have h₁ := Subspace.finrank_add_finrank_dualAnnihilator_eq (H ⊔ U i j)
    have h₂ : finrank F (U i j) = min (q i j) (k + m) := hdim i _
    have h₃ := ham i j
    rw [hK, h₂] at h₀
    unfold prescribedPivots at hle ⊢
    omega
  have hsum : (∑ i, ∑ j, finrank F (H ⊔ U i j : Submodule F V).dualAnnihilator) =
      (∑ i, ∑ j, a i j) + (∑ i, pivotCost (prescribedPivots m (a i)) (q i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pivotCost, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hrow i j
  have h := finrank_joint_add_dualRows hU hK
  rw [hsum, ← add_assoc] at h
  exact h

/-- If the joint codimension at the actual pivots is at most `k * m + 1`,
the total displacement is at most one. -/
theorem total_pivotCost_le_one_of_actual_joint_bound (ham : ∀ i j, a i j ≤ m)
    (hn : finrank F V = k + m) (hH : finrank F H = k) (hG : ∀ i, Monotone (G i))
    (hdim : ∀ i t, finrank F (G i t) = min t (k + m))
    (hsch : ∀ i j, j.val + 1 ≤ intersectionRank H (G i) (prescribedPivots m (a i) j))
    (hbound : finrank F (End F V × (ι → End F V)) ≤
      finrank F (joint H (fun i j ↦ G i
        (actualPivots H (G i) (prescribedPivots m (a i)) (hsch i) j))) + k * m + 1)
    (harea : ∑ i, ∑ j, a i j = k * m) :
    (∑ i, pivotCost (prescribedPivots m (a i))
      (actualPivots H (G i) (prescribedPivots m (a i)) (hsch i))) ≤ 1 := by
  have h := finrank_joint_actual_add_cost ham hn hH hG hdim hsch
  rw [harea] at h
  omega

/-- The lower bound on dimension at the actual pivots gives exact ranks
at all prescribed steps, including a possible one-box boundary. -/
theorem intersectionRank_eq_of_actual_joint_bound (ha : ∀ i, Antitone (a i))
    (ham : ∀ i j, a i j ≤ m)
    (hn : finrank F V = k + m) (hH : finrank F H = k) (hG : ∀ i, Monotone (G i))
    (hdim : ∀ i t, finrank F (G i t) = min t (k + m))
    (hsch : ∀ i j, j.val + 1 ≤ intersectionRank H (G i) (prescribedPivots m (a i) j))
    (hbound : finrank F (End F V × (ι → End F V)) ≤
      finrank F (joint H (fun i j ↦ G i
        (actualPivots H (G i) (prescribedPivots m (a i)) (hsch i) j))) + k * m + 1)
    (harea : ∑ i, ∑ j, a i j = k * m) :
    ∀ i j, intersectionRank H (G i) (prescribedPivots m (a i) j) = j.val + 1 := by
  have hc := total_pivotCost_le_one_of_actual_joint_bound ham hn hH hG hdim hsch hbound harea
  intro i
  apply intersectionRank_eq_of_cost_le_one (hsch i) hH (hG i)
  · exact Submodule.finrank_eq_zero.mp (by rw [hdim, Nat.zero_min])
  · intro t
    rw [hdim, hdim]
    omega
  · exact prescribedPivots_strictMono (ha i) (ham i)
  · exact (Finset.single_le_sum_of_canonicallyOrdered (Finset.mem_univ i)).trans hc

/-- The joint directions at the original steps have codimension `k * m`
under the lower bound at the actual pivots. -/
theorem finrank_joint_add_km_of_actual_joint_bound (ha : ∀ i, Antitone (a i))
    (ham : ∀ i j, a i j ≤ m)
    (hn : finrank F V = k + m) (hH : finrank F H = k) (hG : ∀ i, Monotone (G i))
    (hdim : ∀ i t, finrank F (G i t) = min t (k + m))
    (hsch : ∀ i j, j.val + 1 ≤ intersectionRank H (G i) (prescribedPivots m (a i) j))
    (hbound : finrank F (End F V × (ι → End F V)) ≤
      finrank F (joint H (fun i j ↦ G i
        (actualPivots H (G i) (prescribedPivots m (a i)) (hsch i) j))) + k * m + 1)
    (harea : ∑ i, ∑ j, a i j = k * m) :
    finrank F (joint H (fun i j ↦ G i (prescribedPivots m (a i) j))) + k * m =
      finrank F (End F V × (ι → End F V)) :=
  finrank_joint_add_km_of_cost_le_one ha ham hn hH hG hdim hsch
    (total_pivotCost_le_one_of_actual_joint_bound ham hn hH hG hdim hsch hbound harea) harea

/-- Motions satisfying every flag step with codimension at most `k * m + 1`
give both the prescribed intersection ranks and the source dimension
inequality used by `DivisorMotion`. -/
theorem prescribed_ranks_and_source_bound (ha : ∀ i, Antitone (a i))
    (ham : ∀ i j, a i j ≤ m)
    (hn : finrank F V = k + m) (hH : finrank F H = k) (hG : ∀ i, Monotone (G i))
    (hdim : ∀ i t, finrank F (G i t) = min t (k + m))
    (hsch : ∀ i j, j.val + 1 ≤ intersectionRank H (G i) (prescribedPivots m (a i) j))
    (harea : ∑ i, ∑ j, a i j = k * m)
    {W : Submodule F (End F V × (ι → End F V))} (hw : W ≤ joint H G)
    (hW : finrank F (End F V × (ι → End F V)) ≤ finrank F W + k * m + 1) :
    (∀ i j, finrank F (H ⊓ G i (prescribedPivots m (a i) j) : Submodule F V) = j.val + 1) ∧
    finrank F (joint H (fun i j ↦ G i (prescribedPivots m (a i) j))) ≤ finrank F W + 1 := by
  have hbound : finrank F (End F V × (ι → End F V)) ≤
      finrank F (joint H (fun i j ↦ G i
        (actualPivots H (G i) (prescribedPivots m (a i)) (hsch i) j))) + k * m + 1 := by
    rw [joint_actual_eq_all_steps hH hG hsch]
    have h := Submodule.finrank_mono hw
    omega
  refine ⟨intersectionRank_eq_of_actual_joint_bound ha ham hn hH hG hdim hsch hbound harea, ?_⟩
  have h := finrank_joint_add_km_of_actual_joint_bound ha ham hn hH hG hdim hsch hbound harea
  omega

end ThreePlane
