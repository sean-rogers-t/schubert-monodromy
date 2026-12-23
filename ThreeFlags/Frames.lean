module

public import ThreeFlags.Data

/-!
The upper triangular factor acts on columns. Its diagonal entries are
nonzero, so it preserves every initial column span over an arbitrary field.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Frame

open Module

variable {L ι : Type*} [Field L] {n : ℕ}
  (y : ι × Fin n × Fin n → L)

def basisOfColumns (x : Fin n → Fin n → L) (hx : LinearIndependent L x) :
    Frame L (Fin n) :=
  Basis.mk hx (Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hx, finrank_pi])).ge

theorem basisOfColumns_coe (x : Fin n → Fin n → L) (hx : LinearIndependent L x) :
    ⇑(basisOfColumns x hx) = x := by
  rw [basisOfColumns, Basis.coe_mk]

theorem lower_independent (i : ι) : LinearIndependent L (lower y i) := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c hc k
  by_contra hk
  obtain ⟨j, hj⟩ := (Set.toFinite {j | c j ≠ 0}).exists_minimal ⟨k, hk⟩
  have hz := congrFun hc j
  rw [Finset.sum_apply, Finset.sum_eq_single j] at hz
  · have hne : c j ≠ 0 := hj.1
    exact hne (by simpa [lower] using hz)
  · intro a _ ha
    by_cases h : c a = 0
    · simp [h]
    have hja : j ≤ a := hj.le h
    simp [lower, not_lt.mpr hja, ha]
  · simp

theorem mix_eq_sum (i : ι) (j : Fin n) :
    mix y i j = ∑ l, upper y i j l • lower y i l := by
  funext r
  rw [Finset.sum_apply]
  simp [mix, mul_comm]

variable (hd : ∀ (i : ι) (j : Fin n), y (i,j,j) ≠ 0)

include hd in
theorem mix_independent (i : ι) : LinearIndependent L (mix y i) := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c hc k
  have hsum : (∑ l, (∑ j, c j * upper y i j l) • lower y i l) = 0 := by
    simp_rw [mix_eq_sum y, Finset.smul_sum, smul_smul] at hc
    rw [Finset.sum_comm] at hc
    simp_rw [Finset.sum_smul]
    exact hc
  by_contra hk
  obtain ⟨j, hj⟩ := (Set.toFinite {j | c j ≠ 0}).exists_maximal ⟨k, hk⟩
  have hz := Fintype.linearIndependent_iff.mp (lower_independent y i)
    (fun l ↦ ∑ j, c j * upper y i j l) hsum j
  rw [Finset.sum_eq_single j] at hz
  · have hcj : c j ≠ 0 := hj.1
    exact (mul_ne_zero hcj (hd i j)) (by simpa [upper] using hz)
  · intro a _ ha
    by_cases h : c a = 0
    · simp [h]
    have haj : a < j := lt_of_le_of_ne (hj.le h) ha
    simp [upper, not_le.mpr haj]
  · simp

/-- The full frame obtained from the lower unitriangular representatives
by an invertible upper triangular change of basis. -/
def mixed (i : ι) : Frame L (Fin n) :=
  basisOfColumns (mix y i) (mix_independent y hd i)

theorem mixed_apply (i : ι) (j r : Fin n) :
    mixed y hd i j r = mix y i j r := by
  rw [mixed, basisOfColumns_coe]

/-- Right multiplication by the upper factor preserves every flag step. -/
theorem flag_mixed (i : ι) (t : ℕ) :
    flag (mixed y hd i) t = Submodule.span L ((lower y i) '' {j | j.val < t}) := by
  have hdim := flag_dim (basisOfColumns (lower y i) (lower_independent y i)) t
  unfold flag step at hdim
  rw [basisOfColumns_coe] at hdim
  refine Submodule.eq_of_le_of_finrank_eq ?_ ((flag_dim _ t).trans hdim.symm)
  unfold flag step
  rw [mixed, basisOfColumns_coe]
  apply Submodule.span_le.mpr
  rintro _ ⟨j, hj, rfl⟩
  rw [mix_eq_sum]
  apply Submodule.sum_mem
  intro l _
  by_cases h : l ≤ j
  · apply Submodule.smul_mem
    exact Submodule.subset_span ⟨l, lt_of_le_of_lt (show l.val ≤ j.val from h) hj, rfl⟩
  · simp [upper, h]

end ThreePlane.Frame