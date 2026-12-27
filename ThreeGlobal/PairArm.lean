module

public import ThreeGlobal.PairFiltration

/-!
# Exact subrepresentations and the original minors

Describing a point by arrow matrices and auxiliary subspaces is valid
over nonreduced local rings. In particular the upper bound on the
rank of a cut is a conclusion from the subspaces, not assumed in the
construction of the inverse.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Pair

open Matrix Module ThreePlane.Frame ThreePlane.Bridge

variable {A L ι : Type} [CommRing A] [Field L] {n k m : ℕ}
    {a : ι → Fin k → ℕ}

/-- The coordinate cut for the step j kills the first j columns. -/
theorem firstCols_killed (G : Matrix (Fin n) (Fin n) A) (hd : G.det = 1)
    (j : Fin (n+1)) :
    (firstCols j G).mulVecLin.range ≤ (Matrix.of (suffixRows G j.val)).mulVecLin.ker := by
  rw [range_mulVecLin]
  apply Submodule.span_le.mpr
  rintro _ ⟨c,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext i
  change (suffixRows G j.val i) ⬝ᵥ G.col (initial j c) = 0
  rw [show (suffixRows G j.val i) ⬝ᵥ G.col (initial j c) =
      rowRead (suffixRows G j.val i) (G.col (initial j c)) from (rowRead_apply _ _).symm,
    rowRead_suffixRows hd]
  split
  · rfl
  · rw [ite_eq_right]
    intro he
    have : i.val < j.val := he ▸ c.isLt
    contradiction

theorem mem_firstCols (G : Matrix (Fin n) (Fin n) A) (hd : G.det = 1)
    (j : Fin (n+1)) (v : Fin n → A) (hz : ∀ i : Fin n, j.val ≤ i.val → (G.adjugate *ᵥ v) i = 0) :
    v ∈ (firstCols j G).mulVecLin.range := by
  let u := G.adjugate *ᵥ v
  have hu : firstCols j (1 : Matrix (Fin n) (Fin n) A) *ᵥ (u ∘ initial j) = u := by
    funext i
    by_cases hi : i.val < j.val
    · let r : Fin j.val := ⟨i.val,hi⟩
      have hr : initial j r = i := rfl
      have he (s : Fin j.val) : i = initial j s ↔ s = r := by
        rw [← hr]
        exact ⟨fun h => (Fin.castLE_injective _ h).symm, fun h => congrArg _ h.symm⟩
      simp [firstCols, Matrix.mulVec, dotProduct, Matrix.one_apply, he, hr]
    · have he (s : Fin j.val) : i ≠ initial j s := by
        intro eq
        subst i
        exact hi s.isLt
      simp [firstCols, Matrix.mulVec, dotProduct, he, u, hz i (by omega)]
  refine ⟨u ∘ initial j,?_⟩
  rw [mulVecLin_apply, show firstCols j G = G * firstCols j 1 by rw [firstCols_mul, mul_one],
    ← mulVec_mulVec, hu]
  rw [show u = _ from rfl, mulVec_mulVec, Matrix.mul_adjugate, hd, one_smul, one_mulVec]

variable [Fintype ι] (s : Shape a n m)

/-- The ordinal of the marked step, including a possible end step n. -/
def mark (i : ι) (j : Fin k) : Fin (n+1) :=
  ⟨prescribedPivots m (a i) j, by have := s.size; unfold prescribedPivots; omega⟩

theorem mark_strict (i : ι) : StrictMono (mark s i) := by
  intro u v h
  exact prescribedPivots_strictMono (s.rows i) (s.bound i) h

abbrev heights (i : ι) : Fin (n+1) → ℕ := count (mark s i)

variable {H : Submodule A (Fin n → A)} {y : ι × Fin n × Fin n → A}
    {w : A →+* L} [IsLocalHom w] {V : Submodule L (Fin n → L)}

def ExactPlane (a : ι → Fin k → ℕ) (m : ℕ) (y : ι × Fin n × Fin n → L)
    (V : Submodule L (Fin n → L)) : Prop :=
  finrank L V = k ∧ ∀ i j, finrank L ↥(V ⊓ steps (cellFrame y) a m i j) = j.val + 1

variable (gH : Good k H) (red : extend w H = V)
  (ex : ExactPlane a m (w ∘ y) V)
  (i : ι) (f : OpenArrows n A)
  (hf : ∀ j, (f.val.comp j).mulVecLin.range = (firstCols j (cellMatrix y i)).mulVecLin.range)

include gH red ex hf

theorem image_exact (c : Chain (heights s i) f.val H) (j : Fin k) :
    c.image (mark s i j) = H ⊓ (Matrix.of (cellRows y a m (i,j))).mulVecLin.ker ∧
      ∀ (u : Fin (Solution.bound k (i,j) + 1) → Fin n)
        (x : Fin (Solution.bound k (i,j) + 1) → H),
        (Matrix.of fun b d => rowRead (cellRows y a m (i,j) (u b)) (x d)).det = 0 := by
  have g := c.image_good f (mark s i j)
  change Good (count (mark s i) (mark s i j)) _ at g
  rw [count_mark (mark_strict s i)] at g
  have kill : ∀ v ∈ c.image (mark s i j), Matrix.of (cellRows y a m (i,j)) *ᵥ v = 0 := by
    intro v hv
    have hv' : v ∈ (f.val.comp (mark s i j)).mulVecLin.range :=
      by obtain ⟨v,_,hv⟩ := hv; exact ⟨v,hv⟩
    rw [hf] at hv'
    exact firstCols_killed _ (cellMatrix_det y i) _ hv'
  obtain ⟨X,D,hd,rfl⟩ := gH
  rw [extend_range] at red
  have hr := rowSpans_rank (specialize_cellRows y a m w) red ex.1 ex.2 (i,j)
  obtain ⟨hu,V',hv⟩ := mark_decomposition hd g (c.image_le _) kill
    (by simp only [Solution.bound]; omega) hr
  exact ⟨hu,mark_cuts hv⟩

theorem chain_unique : Subsingleton (Chain (heights s i) f.val H) :=
  ⟨fun c e => Chain.unique_on_marks f (mark_strict s i) c e fun j =>
    (image_exact s gH red ex i f hf c j).1.trans (image_exact s gH red ex i f hf e j).1.symm⟩

end ThreePlane.Pair
