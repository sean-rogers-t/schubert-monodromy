module

public import ThreeGlobal.PairArm

/-!
# A Schubert solution from a simultaneous matrix factorization

The first `k` columns of a common invertible factor span the candidate plane.
In each flag, an upper triangular right factor preserves every initial span.
The marked columns of the middle factor therefore supply independent vectors
in the prescribed intersections.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile.Tile

open Matrix Module ThreePlane.Frame ThreePlane.Pair

variable {L ι : Type} [Field L] {n k m : ℕ}

private def firstSpan (M : Matrix (Fin n) (Fin n) L) (d : Fin (n+1)) :
    Submodule L (Fin n → L) :=
  Submodule.span L (Set.range (M.col ∘ initial d))

variable {M N : Matrix (Fin n) (Fin n) L}

private theorem firstSpan_dim (hM : LinearIndependent L M.col) (d : Fin (n+1)) :
    finrank L (firstSpan M d) = d.val := by
  rw [firstSpan, finrank_span_eq_card (hM.comp (initial d) (Fin.castLE_injective _)),
    Fintype.card_fin]

private theorem col_mem_firstSpan (M : Matrix (Fin n) (Fin n) L) {d : Fin (n+1)}
    {c : Fin n} (hc : c.val < d.val) : M.col c ∈ firstSpan M d :=
  Submodule.subset_span ⟨⟨c.val,hc⟩,rfl⟩

private theorem col_mul_mem (M : Matrix (Fin n) (Fin n) L) {d : Fin (n+1)} {c : Fin n}
    (h : ∀ r : Fin n, d.val ≤ r.val → N r c = 0) :
    (M * N).col c ∈ firstSpan M d := by
  rw [col_mul_eq_mulVec_col, mulVec_eq_sum]
  apply Submodule.sum_mem
  intro r _
  rw [op_smul_eq_smul, Matrix.col_apply]
  rcases lt_or_ge r.val d.val with hr | hr
  · exact Submodule.smul_mem _ _ (col_mem_firstSpan M hr)
  · rw [h r hr, zero_smul]
    exact Submodule.zero_mem _

private theorem flag_eq_firstSpan {f : Frame L (Fin n)}
    (hM : LinearIndependent L M.col) (hN : ∀ r c, c < r → N r c = 0)
    (hf : ∀ j, f j = (M * N).col j) (d : Fin (n+1)) :
    flag f d.val = firstSpan M d := by
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨c,hc,rfl⟩
    rw [hf]
    exact col_mul_mem M fun r hr => hN r c (Fin.lt_def.mpr (lt_of_lt_of_le hc hr))
  · rw [flag_dim, firstSpan_dim hM, min_eq_left (Nat.le_of_lt_succ d.isLt)]

variable [Fintype ι] {a : ι → Fin k → ℕ}

/-- A simultaneous factorization with the marked columns supported on the first
`k` rows of the middle factors gives a solution for the original flags. -/
theorem exists_solution (s : Shape a n m) {G : Matrix (Fin n) (Fin n) L} (hG : IsUnit G)
    {A B : ι → Matrix (Fin n) (Fin n) L}
    (BU : ∀ i r c, c < r → B i r c = 0)
    (AP : ∀ i (c : Fin n), (∃ j, c.val + 1 = (mark s i j).val) →
      ∀ r : Fin n, k ≤ r.val → A i r c = 0)
    {g : ι → Frame L (Fin n)} (col : ∀ i j, g i j = (G * A i * B i).col j) :
    ∃ H, Solution g a m H := by
  let d : Fin (n+1) := ⟨k, by have := s.size; omega⟩
  refine ⟨firstSpan G d, firstSpan_dim (linearIndependent_cols_of_isUnit hG) d, ?_⟩
  intro i j
  have hprod : LinearIndependent L (G * A i * B i).col := by
    rw [← funext (col i)]
    exact (g i).linearIndependent
  have hM : LinearIndependent L (G * A i).col :=
    linearIndependent_cols_of_isUnit (isUnit_of_mul_isUnit_left
      (linearIndependent_col_iff_isUnit.mp hprod))
  have hpos (u : Fin k) : mark s i u ≠ 0 := by
    apply ne_of_gt
    have := s.bound i u
    change 0 < prescribedPivots m (a i) u
    unfold prescribedPivots
    omega
  let p (u : Fin k) := (mark s i u).pred (hpos u)
  have hp (u : Fin k) : (p u).val + 1 = (mark s i u).val :=
    congrArg Fin.val (Fin.succ_pred _ (hpos u))
  have hi : Function.Injective p := by
    intro u v huv
    apply (mark_strict s i).injective
    exact Fin.ext (by rw [← hp, ← hp, huv])
  let q := Fin.castLE (show j.val + 1 ≤ k from j.isLt)
  have li := hM.comp (p ∘ q) (hi.comp (Fin.castLE_injective _))
  change j.val + 1 ≤ finrank L ↥(firstSpan G d ⊓ flag (g i) (mark s i j).val)
  rw [flag_eq_firstSpan hM (BU i) (col i)]
  suffices h : Submodule.span L (Set.range ((G * A i).col ∘ (p ∘ q))) ≤
      firstSpan G d ⊓ firstSpan (G * A i) (mark s i j) by
    simpa only [finrank_span_eq_card li, Fintype.card_fin] using Submodule.finrank_mono h
  apply Submodule.span_le.mpr
  rintro _ ⟨t,rfl⟩
  refine ⟨col_mul_mem G (AP i (p (q t)) ⟨q t,hp (q t)⟩), col_mem_firstSpan _ ?_⟩
  have ht : q t ≤ j := Nat.le_of_lt_succ t.isLt
  exact Nat.lt_of_succ_le ((hp (q t)).trans_le ((mark_strict s i).monotone ht))

end ThreePlane.Profile.Tile
