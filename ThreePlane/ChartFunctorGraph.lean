module

public import ThreePlane.AffinePoint

/-!
# Graph coordinates for normalized arrays

The retraction splits the underlying vector space as H and the kernel K.
A normalized bilinear array is freely specified by its entries on K-duals.
Choosing bases of K and H gives the usual rectangular graph matrix.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Affine

open Module

variable {L V S J : Type*} [Field L] [AddCommGroup V] [Module L V] {H : Submodule L V}
    {A : Type*} [CommRing A] [Algebra L A]

/-- The projection to the complementary summand. -/
def Retraction.off (p : Retraction H) : V →ₗ[L] p.p.ker :=
  LinearMap.codRestrict _ (LinearMap.id - p.p) (by
    intro x
    change p.p (x - p.p x) = 0
    rw [map_sub, p.fixes _ (p.lands _), sub_self])

variable (p : Retraction H)

theorem Retraction.off_apply (x : V) : (p.off x).val = x - p.p x := rfl

theorem Retraction.off_H (x : H) : p.off x = 0 := by
  apply Subtype.ext
  change x.val - p.p x = 0
  rw [p.fixes _ x.property, sub_self]

theorem Retraction.off_ker (x : p.p.ker) : p.off x = x := by
  apply Subtype.ext
  change x.val - p.p x = x.val
  rw [LinearMap.mem_ker.mp x.property, sub_zero]

/-- The two parts of a covector in the splitting specified by the retraction. -/
theorem Retraction.split_dual (φ : Dual L V) :
    φ.comp p.p + (φ.comp p.p.ker.subtype).comp p.off = φ := by
  ext x
  change φ (p.p x) + φ (x - p.p x) = φ x
  rw [← map_add, add_sub_cancel]

/-- The projection of a normalized family of columns is the identity on H. -/
def Normalized (p : Retraction H) (M : Dual L V →ₗ[L] H →ₗ[L] A) : Prop :=
  ∀ (φ : Dual L V) (x : H), M (φ.comp p.p) x = algebraMap L A (φ x)

/-- Supply the identity component of the columns and keep the given
complementary component. -/
def graphLift (N : Dual L p.p.ker →ₗ[L] H →ₗ[L] A) : Dual L V →ₗ[L] H →ₗ[L] A :=
  H.subtype.dualMap.compr₂ (Algebra.linearMap L A) + N.comp p.p.ker.subtype.dualMap

theorem graphLift_apply (N : Dual L p.p.ker →ₗ[L] H →ₗ[L] A) (φ : Dual L V) (x : H) :
    graphLift p N φ x = algebraMap L A (φ x) + N (φ.comp p.p.ker.subtype) x := rfl

theorem graphLift_normalized (N : Dual L p.p.ker →ₗ[L] H →ₗ[L] A) :
    Normalized p (graphLift p N) := by
  intro φ x
  have hz : (φ.comp p.p).comp p.p.ker.subtype = 0 := by
    ext y
    change φ (p.p y) = 0
    rw [LinearMap.mem_ker.mp y.property, map_zero]
  rw [graphLift_apply, hz, map_zero, LinearMap.zero_apply, add_zero, LinearMap.comp_apply,
    p.fixes _ x.property]

/-- Forgetting the identity component and adjoining it are inverse. -/
def normalizedEquiv (A : Type*) [CommRing A] [Algebra L A] :
    {M : Dual L V →ₗ[L] H →ₗ[L] A // Normalized p M} ≃
      (Dual L p.p.ker →ₗ[L] H →ₗ[L] A) where
  toFun M := M.val.comp p.off.dualMap
  invFun N := ⟨_, graphLift_normalized p N⟩
  left_inv M := by
    apply Subtype.ext
    apply LinearMap.ext
    intro φ
    apply LinearMap.ext
    intro x
    change graphLift p (M.val.comp p.off.dualMap) φ x = M.val φ x
    rw [graphLift_apply, ← M.property φ x]
    change M.val (φ.comp p.p) x + M.val ((φ.comp p.p.ker.subtype).comp p.off) x = _
    rw [← LinearMap.add_apply, ← map_add, p.split_dual]
  right_inv N := by
    apply LinearMap.ext
    intro ψ
    apply LinearMap.ext
    intro x
    have hψ : (ψ.comp p.off).comp p.p.ker.subtype = ψ := by
      ext y
      change ψ (p.off y) = ψ y
      rw [p.off_ker]
    change graphLift p N (ψ.comp p.off) x = N ψ x
    rw [graphLift_apply, LinearMap.comp_apply, p.off_H, map_zero, map_zero, zero_add, hψ]

section Rectangular

variable {W : Type*} [AddCommGroup W] [Module L W]
    (q : Basis S L W) (c : Basis J L H)

/-- Entries on the dual basis of the complementary space and a basis of H. -/
def arrayMatrixEquiv [Finite S] (A : Type*) [CommRing A] [Algebra L A] :
    (Dual L W →ₗ[L] H →ₗ[L] A) ≃ Matrix S J A := by
  classical
  refine {
    toFun := fun N ↦ Matrix.of fun s j ↦ N (q.coord s) (c j)
    invFun := fun Y ↦ q.dualBasis.constr L fun s ↦ c.constr L fun j ↦ Y s j
    left_inv := ?_
    right_inv := ?_
  }
  · intro N
    apply q.dualBasis.ext
    intro s
    apply c.ext
    intro j
    rw [Basis.constr_basis, Basis.constr_basis, Basis.coe_dualBasis]
    rfl
  · intro Y
    apply Matrix.ext
    intro s j
    change (q.dualBasis.constr L fun i ↦ c.constr L fun l ↦ Y i l) (q.coord s) (c j) = Y s j
    rw [← Basis.coe_dualBasis q, Basis.constr_basis, Basis.constr_basis]

theorem arrayMatrixEquiv_apply [Finite S] (N : Dual L W →ₗ[L] H →ₗ[L] A) (s : S) (j : J) :
    arrayMatrixEquiv q c A N s j = N (q.coord s) (c j) := rfl

theorem arrayMatrixEquiv_symm_apply [Fintype S] (Y : Matrix S J A) (ψ : Dual L W) (j : J) :
    (arrayMatrixEquiv q c A).symm Y ψ (c j) =
      ∑ s, algebraMap L A (ψ (q s)) * Y s j := by
  classical
  let N := (arrayMatrixEquiv q c A).symm Y
  have hN (s : S) : N (q.dualBasis s) (c j) = Y s j := by
    rw [Basis.coe_dualBasis, ← arrayMatrixEquiv_apply]
    exact congrArg (fun Z : Matrix S J A ↦ Z s j) ((arrayMatrixEquiv q c A).apply_symm_apply Y)
  change N ψ (c j) = _
  conv_lhs => rw [← q.dualBasis.sum_repr ψ]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, hN, Basis.dualBasis_repr, Algebra.smul_def]

end Rectangular

variable (q : Basis S L p.p.ker) (c : Basis J L H)

/-- Normalized columns correspond to unrestricted rectangular graph matrices. -/
def graphEquiv [Finite S] (A : Type*) [CommRing A] [Algebra L A] :
    {M : Dual L V →ₗ[L] H →ₗ[L] A // Normalized p M} ≃ Matrix S J A :=
  (normalizedEquiv p A).trans (arrayMatrixEquiv q c A)

theorem graphEquiv_apply [Finite S] (M : {M : Dual L V →ₗ[L] H →ₗ[L] A // Normalized p M})
    (s : S) (j : J) :
    graphEquiv p q c A M s j = M.val ((q.coord s).comp p.off) (c j) := rfl

/-- The j-th column is the j-th source vector plus its graph displacement. -/
theorem graphEquiv_symm_apply [Fintype S] (Y : Matrix S J A) (φ : Dual L V) (j : J) :
    ((graphEquiv p q c A).symm Y).val φ (c j) =
      algebraMap L A (φ (c j)) + ∑ s, algebraMap L A (φ (q s)) * Y s j := by
  change graphLift p ((arrayMatrixEquiv q c A).symm Y) φ (c j) = _
  rw [graphLift_apply, arrayMatrixEquiv_symm_apply]
  rfl

end ThreePlane.Affine
