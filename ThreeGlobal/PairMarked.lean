module

public import ThreeGlobal.PairGood
public import ThreeBridge.AdaptSparse

/-!
# A marked intersection over a local test ring

A split h-plane in the kernel of a rank-at-least-(k-h) cut forces
the next minors to vanish. It is then the entire kernel on the
solution plane. We keep the factorization over the original ring.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Pair

open Matrix ThreePlane.Bridge ThreePlane.Affine

variable {A L : Type} [CommRing A] [Field L] {n k h r : ℕ}
    {H U : Submodule A (Fin n → A)}

theorem Good.eq_of_le (g : Good h U) (g' : Good h H) (le : U ≤ H) : U = H := by
  obtain ⟨X,D,hd,rfl⟩ := g
  obtain ⟨Y,E,he,rfl⟩ := g'
  have hy : Y * (E * X) = X := by
    ext i j
    obtain ⟨v,hv⟩ := le (show X.col j ∈ X.mulVecLin.range from
      ⟨Pi.single j 1, Matrix.mulVec_single_one X j⟩)
    change Y *ᵥ v = X.col j at hv
    change (Y *ᵥ (E *ᵥ X.col j)) i = _
    rw [← hv, mulVec_mulVec _ E Y, he, one_mulVec, hv]
    rfl
  have hi : (E * X) * (D * Y) = 1 :=
    mul_eq_one_comm.mp (by rw [Matrix.mul_assoc, hy, hd])
  exact (congrArg (fun Z : Matrix (Fin n) (Fin h) A => Z.mulVecLin.range)
    hy.symm).trans (range_change_basis _ (IsUnit.of_mul_eq_one _ hi))

theorem split_select {M : Matrix (Fin n) (Fin k) A}
    {w : A →+* L} [IsLocalHom w] (hr : (M.map w).rank = r) :
    ∃ (S : Matrix (Fin r) (Fin n) A) (T : Matrix (Fin k) (Fin r) A),
      S * M * T = 1 := by
  obtain ⟨s,t,h⟩ := unit_minor_of_rank hr
  let S := (1 : Matrix (Fin n) (Fin n) A).submatrix s id
  have hs : S * M = M.submatrix s id := by
    unfold S
    exact (Matrix.submatrix_mul 1 M s id id Function.bijective_id).symm.trans
      (by rw [Matrix.one_mul])
  have he : M.submatrix s id * pivotInclusion A t = M.submatrix s t := by
    ext i j
    exact congrFun (M.mulVec_single_one (t j)) (s i)
  refine ⟨S,pivotInclusion A t * (M.submatrix s t)⁻¹, ?_⟩
  rw [hs, ← Matrix.mul_assoc, he, Matrix.mul_nonsing_inv _ h]

theorem range_proj {X : Matrix (Fin n) (Fin k) A} {D : Matrix (Fin k) (Fin n) A}
    (hd : D * X = 1) {v : Fin n → A} (hv : v ∈ X.mulVecLin.range) :
    X *ᵥ (D *ᵥ v) = v := by
  obtain ⟨z,rfl⟩ := hv
  rw [mulVecLin_apply, mulVec_mulVec _ D X, hd, one_mulVec]

/-- A split kernel of the expected rank and a complementary pivot
matrix give a decomposition over the test ring. -/
theorem mark_decomposition {X : Matrix (Fin n) (Fin k) A}
    {D : Matrix (Fin k) (Fin n) A} {M : Matrix (Fin n) (Fin n) A} {w : A →+* L}
    [IsLocalHom w] (hd : D * X = 1) (g : Good h U) (le : U ≤ X.mulVecLin.range)
    (kill : ∀ u ∈ U, M *ᵥ u = 0)
    (hk : h + r = k) (hr : ((M * X).map w).rank = r) :
    U = X.mulVecLin.range ⊓ M.mulVecLin.ker ∧
    ∃ V : Matrix (Fin n) (Fin r) A, ∀ v ∈ X.mulVecLin.range,
      M *ᵥ v ∈ V.mulVecLin.range := by
  obtain ⟨Y,E,he,rfl⟩ := g
  obtain ⟨S,T,hs⟩ := split_select hr
  have hy : X * (D * Y) = Y := by
    ext i j
    exact congrFun (range_proj hd (le (show Y.col j ∈ Y.mulVecLin.range from
      ⟨Pi.single j 1, Matrix.mulVec_single_one Y j⟩))) i
  have hz : M * Y = 0 := by
    ext i j
    exact congrFun (kill (Y.col j) ⟨Pi.single j 1, Matrix.mulVec_single_one Y j⟩) i
  let N := S * (M * X)
  let B := D * Y
  let C := T - B * (E * X * T)
  have eb : E * X * B = 1 := by rw [show B = _ from rfl, Matrix.mul_assoc, hy, he]
  have nb : N * B = 0 := by
    unfold N B
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hy, hz, Matrix.mul_zero]
  have inv : (fromRows (E * X) N) * (fromCols B C) = 1 := by
    have nc : N * C = 1 := by
      unfold C
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, nb, Matrix.zero_mul, sub_zero]
      exact hs
    have ec : E * X * C = 0 := by
      unfold C
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, eb, Matrix.one_mul, sub_self]
    rw [fromRows_mul_fromCols, eb, nb, ec, nc, fromBlocks_one]
  have eq := (Matrix.mul_eq_one_comm_of_card_eq (Fin h ⊕ Fin r) (Fin k) A (by simpa using hk)).mp inv
  rw [fromCols_mul_fromRows] at eq
  have factor (v : Fin n → A) (hv : v ∈ X.mulVecLin.range) :
      v = Y *ᵥ (E *ᵥ v) + (X * C) *ᵥ S *ᵥ M *ᵥ v := by
    obtain ⟨z,rfl⟩ := hv
    have hh := congrArg (fun Z => X *ᵥ Z *ᵥ z) eq
    rw [one_mulVec, add_mulVec, mulVec_add, ← mulVec_mulVec z B _, ← mulVec_mulVec z C _,
      mulVec_mulVec _ X B,
      show X * B = Y from hy, mulVec_mulVec _ X C] at hh
    simpa only [N, mulVecLin_apply, mulVec_mulVec] using hh.symm
  constructor
  · apply le_antisymm (le_inf le (fun u hu => kill u hu))
    intro v hv
    obtain ⟨hx,hm⟩ := hv
    change M *ᵥ v = 0 at hm
    have hh := factor v hx
    rw [hm, mulVec_zero, mulVec_zero, add_zero] at hh
    exact ⟨_,hh.symm⟩
  · refine ⟨M * (X * C), fun v hv => ⟨S *ᵥ M *ᵥ v, ?_⟩⟩
    have hh := congrArg (M.mulVecLin) (factor v hv)
    rw [map_add, mulVecLin_apply, mulVecLin_apply, mulVecLin_apply,
      mulVec_mulVec _ M Y, hz, zero_mulVec, zero_add, mulVec_mulVec _ M (X * C)] at hh
    exact hh.symm

theorem mark_cuts {M : Matrix (Fin n) (Fin n) A}
    {V : Matrix (Fin n) (Fin r) A} (hg : ∀ v ∈ H, M *ᵥ v ∈ V.mulVecLin.range)
    (i : Fin (r+1) → Fin n) (x : Fin (r+1) → H) :
    (Matrix.of fun a b => rowRead (M (i a)) (x b)).det = 0 := by
  let R : Fin n → Module.Dual A (Fin n → A) := fun j => LinearMap.proj j
  let T : Module.Dual A (Fin n → A) →ₗ[A] (Fin n → A) →ₗ[A] A := LinearMap.id
  have hv : VanishingMinors (r+1) (Matrix.of fun u v => T (R u) (V.col v)) := by
    intro _ b
    have := Fintype.card_le_of_injective _ b.injective
    simp at this
  have hh := hv.of_spans (R ∘ i) (fun j => M *ᵥ (x j).val)
    (fun u => Submodule.subset_span ⟨i u, rfl⟩)
    (fun j => by rw [← Matrix.range_mulVecLin]; exact hg _ (x j).property)
  convert hh using 2
  ext a b
  exact rowRead_apply _ _

end ThreePlane.Pair
