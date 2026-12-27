module

public import ThreeGlobal.RealizeIndividual
public import ThreeGlobal.ExchangeExampleFlags

/-!
# Triangular coordinates using only the needed flag columns

Complete a rectangular parameter array with identity columns before
multiplying the lower and upper triangular matrices. The omitted
columns stay constant and contribute no field parameters.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open ThreePlane.Frame ThreePlane.Cover

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {d r : ℕ}

abbrev Short (L ι : Type) (d r : ℕ) := Values L ι (Fin r) d

def fill (x : Short L ι d r) (s : Entry ι (Fin d) d) :=
  if h : s.2.1.val < r then x (s.1,⟨s.2.1.val,h⟩,s.2.2)
  else if s.2.1 = s.2.2 then 1 else 0

def front (hr : r ≤ d) (y : Values L ι (Fin d) d) : Short L ι d r :=
  fun s => y (s.1,Fin.castLE hr s.2.1,s.2.2)

def shortMix (hr : r ≤ d) (x : Short L ι d r) : Short L ι d r :=
  front hr (mixEntries (fill x))

theorem front_fill (hr : r ≤ d) (x : Short L ι d r) : front hr (fill x) = x := by
  funext ⟨i,j,a⟩
  simp [front,fill,j.isLt]

theorem mix_tail (x : Short L ι d r) (i : ι) (j a : Fin d) (hj : ¬j.val < r) :
    mix (fill x) i j a = if j = a then 1 else 0 := by
  unfold mix
  rw [Finset.sum_eq_single j]
  · simp [upper,lower,fill,hj]
  · intro b _ ne
    simp [upper,fill,hj,Ne.symm ne]
  simp

theorem fill_mix (hr : r ≤ d) (x : Short L ι d r) :
    fill (shortMix hr x) = mixEntries (fill x) := by
  funext ⟨i,j,a⟩
  by_cases hj : j.val < r
  · simp [fill,shortMix,front,hj]
  simp [fill,mixEntries,hj,mix_tail x i j a hj]

theorem fill_field (K : Type) [Field K] [Algebra K L] (hr : r ≤ d) (x : Short L ι d r) :
    IntermediateField.adjoin K (Set.range (fill x)) =
      IntermediateField.adjoin K (Set.range x) := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i,j,a⟩,rfl⟩
    change fill x (i,j,a) ∈ IntermediateField.adjoin K (Set.range x)
    unfold fill
    split
    · exact IntermediateField.subset_adjoin _ _ (Set.mem_range_self _)
    split <;> simp
  apply IntermediateField.adjoin_le_iff.mpr
  intro z hz
  obtain ⟨t,rfl⟩ := hz
  have eq := congrFun (front_fill hr x) t
  exact IntermediateField.subset_adjoin _ _ ⟨_,eq⟩

theorem fill_diagonal {x : Short L ι d r} (hi : AlgebraicIndependent K x) (i j) :
    fill x (i,j,j) ≠ 0 := by
  unfold fill
  split
  · exact hi.ne_zero _
  simp

theorem shortMix_field (hr : r ≤ d) {x : Short L ι d r} (hi : AlgebraicIndependent K x) :
    IntermediateField.adjoin K (Set.range (shortMix hr x)) =
      IntermediateField.adjoin K (Set.range x) := by
  rw [← fill_field K hr,fill_mix,unmix_field K (fill_diagonal hi),fill_field K hr]

theorem shortMix_free [Finite ι] (hr : r ≤ d) {x : Short L ι d r}
    (hi : AlgebraicIndependent K x) : AlgebraicIndependent K (shortMix hr x) := by
  apply entries_independent_of_full_trdeg
  rw [shortMix_field hr hi]
  exact entries_trdeg_lower_bound (x := x) id hi

end ThreePlane.Exchange.Realize
