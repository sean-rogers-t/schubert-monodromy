module

public import ThreeGlobal.ProfileStable
import ThreeGlobal.ProfileSupportPlanes
import Schubert.PenSimpleGeneric
import Mathlib.Tactic.Abel

/-!
# Arbitrary arrow variations at independent entries

Prescribe the derivatives of all arrow entries. At each vertex take a
single basis adapted to both planes. Subtracting the velocity of this
basis from the entrywise derivative preserves both planes. The product
rule then splits every arrow variation into the induced basis change
and a matrix preserving the two incidences.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile

open ThreePlane.Pair Matrix

variable {K L ι : Type} [Field K] [Field L] [Algebra K L]
    {m n k : ℕ} {h : ι → Fin (n+1) → ℕ}

private theorem derivative_mulVec (D : Derivation K L L)
    (M : Matrix (Fin m) (Fin n) L) (x : Fin n → L) :
    D ∘ (M *ᵥ x) = M *ᵥ (D ∘ x) + (M.map D) *ᵥ x := by
  funext i
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Pi.add_apply, map_sum,
    Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, Matrix.map_apply]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

/-- In a moving basis the derivative corrected by its velocity preserves
the given subspace. -/
private def Preserves (D : Derivation K L L) (X : Matrix (Fin n) (Fin n) L)
    (U : Submodule L (Fin n → L)) : Prop :=
  ∀ x ∈ U, D ∘ x - X *ᵥ x ∈ U

private theorem preserves_coordinate (D : Derivation K L L)
    (g : GeneralLinearGroup (Fin n) L) (p : ℕ → Prop) :
    Preserves D (g.val.map D * (g⁻¹).val)
      ((coordinatePlane L n p).map g.val.mulVecLin) := by
  rintro _ ⟨x,hx,rfl⟩
  rw [Matrix.mulVecLin_apply, derivative_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, add_sub_cancel_right]
  refine ⟨D ∘ x, ?_, rfl⟩
  intro i hi
  rw [Function.comp_apply, hx i hi, map_zero]

private theorem vertex_velocity (z : ChainPair h k L) (D : Derivation K L L)
    (v : ArmVertex ι n) :
    ∃ X : Matrix (Fin (armDim v)) (Fin (armDim v)) L,
      Preserves D X (z.leftAt v) ∧ Preserves D X (z.rightAt v) := by
  obtain ⟨hl,hr,hi⟩ := support_ranks L h k (code z) (feasible_of_code z) v
  obtain ⟨g,gl,gr⟩ := align_planes (finrank_of_good hl) (finrank_of_good hr)
    (finrank_of_good (z.good_leftAt v)) (finrank_of_good (z.good_rightAt v)) hi
  rw [← gl, ← gr]
  exact ⟨_, preserves_coordinate D g _, preserves_coordinate D g _⟩

private theorem stable_velocity {D : Derivation K L L}
    {U : Submodule L (Fin n → L)} {V : Submodule L (Fin m → L)}
    {X : Matrix (Fin n) (Fin n) L} {Y : Matrix (Fin m) (Fin m) L}
    {M : Matrix (Fin m) (Fin n) L}
    (hu : Preserves D X U) (hv : Preserves D Y V) (hm : Carries M U V) :
    M.map D - (Y * M - M * X) ∈ stable U V := by
  intro x hx
  have ht := V.sub_mem (hv _ (hm x hx)) (hm _ (hu x hx))
  rw [derivative_mulVec, Matrix.mulVec_sub] at ht
  rw [Matrix.sub_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  convert ht using 1
  abel

/-- At a pair with algebraically independent arrow entries, every arrow
variation is induced by a simultaneous vertex change modulo the matrices
carrying both source planes into the corresponding target planes. -/
theorem velocity [CharZero K] [Fintype ι] (z : ChainPair h k L)
    (hi : AlgebraicIndependent K (entries z.ar)) (N : Motions ι n L) :
    ∃ X : Changes ι n L, ∀ b : ArmArrow ι n, N b - deltaAt z.ar X b ∈
      (stable (z.leftAt (armSource b)) (z.leftAt (armTarget b)) ⊓
        stable (z.rightAt (armSource b)) (z.rightAt (armTarget b)) : Submodule L _) := by
  let : Fintype (Entry ι n) := Fintype.ofFinite _
  have : CharZero L := Algebra.charZero_of_charZero K L
  obtain ⟨D, hD⟩ := Schubert.PenSimple.prescribe hi (fun t => N t.1 t.2.1 t.2.2)
  choose X hl hr using vertex_velocity z D
  refine ⟨X, fun b => ?_⟩
  have he : N b = (matrixOf z.ar b).map D := by
    ext i j
    exact (hD ⟨b,i,j⟩).symm
  rw [he, deltaAt, matrixOf_pair]
  exact ⟨stable_velocity (hl _) (hl _) (z.carries_leftAt b),
    stable_velocity (hr _) (hr _) (z.carries_rightAt b)⟩

end ThreePlane.Profile
