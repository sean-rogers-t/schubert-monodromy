module

public import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Module

@[expose] public section

/-!
# Frames above a graph chart

In a splitting of the ambient module, a frame with invertible first
projection is a graph frame followed by a change of basis. Its image
depends only on the graph. The product formula for the frame also
gives an invertible linear change of coordinates on variations.
-/

noncomputable section
namespace Schubert.GrassGraph

variable {R D C V : Type*} [CommRing R]
  [AddCommGroup D] [Module R D] [AddCommGroup C] [Module R C]
  [AddCommGroup V] [Module R V] (e : V ≃ₗ[R] D × C)

def p : V →ₗ[R] D := (LinearMap.fst R D C).comp e.toLinearMap
def q : V →ₗ[R] C := (LinearMap.snd R D C).comp e.toLinearMap

/-- Allow any endomorphism in the frame formula so it can be varied freely. -/
def assemble (W : D →ₗ[R] C) (A : D →ₗ[R] D) : D →ₗ[R] V :=
  e.symm.toLinearMap.comp (A.prod (W.comp A))

theorem assemble_apply (W : D →ₗ[R] C) (A : D →ₗ[R] D) (x : D) :
    assemble e W A x = e.symm (A x, W (A x)) := rfl

@[simp] theorem p_assemble (W : D →ₗ[R] C) (A : D →ₗ[R] D) (x : D) :
    p e (assemble e W A x) = A x :=
  congrArg Prod.fst (e.apply_symm_apply (A x, W (A x)))

@[simp] theorem q_assemble (W : D →ₗ[R] C) (A : D →ₗ[R] D) (x : D) :
    q e (assemble e W A x) = W (A x) :=
  congrArg Prod.snd (e.apply_symm_apply (A x, W (A x)))

def firstBlock (F : {F : D →ₗ[R] V // Function.Bijective ((p e).comp F)}) :
    D ≃ₗ[R] D := LinearEquiv.ofBijective ((p e).comp F.val) F.property

def makeFrame (W : D →ₗ[R] C) (A : D ≃ₗ[R] D) :
    {F : D →ₗ[R] V // Function.Bijective ((p e).comp F)} :=
  ⟨assemble e W A.toLinearMap, by
    have h : (p e).comp (assemble e W A.toLinearMap) = A.toLinearMap :=
      LinearMap.ext (p_assemble e W A.toLinearMap)
    rw [h]
    exact A.bijective⟩

/-- Decompose a frame into its graph and the invertible first block. -/
def frameEquiv :
    {F : D →ₗ[R] V // Function.Bijective ((p e).comp F)} ≃
      (D →ₗ[R] C) × (D ≃ₗ[R] D) where
  toFun F := (((q e).comp F.val).comp (firstBlock e F).symm.toLinearMap, firstBlock e F)
  invFun u := makeFrame e u.1 u.2
  left_inv F := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply e.injective
    change e (e.symm (firstBlock e F x,
      q e (F.val ((firstBlock e F).symm (firstBlock e F x))))) = e (F.val x)
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
    rfl
  right_inv := by
    rintro ⟨W, A⟩
    have h : firstBlock e (makeFrame e W A) = A :=
      LinearEquiv.ext (p_assemble e W A.toLinearMap)
    refine Prod.ext ?_ h
    change ((q e).comp (assemble e W A.toLinearMap)).comp
      (firstBlock e (makeFrame e W A)).symm.toLinearMap = W
    rw [h]
    apply LinearMap.ext
    intro x
    change q e (assemble e W A.toLinearMap (A.symm x)) = W x
    rw [q_assemble]
    exact congrArg W (A.apply_symm_apply x)

theorem inverse_apply (W : D →ₗ[R] C) (A : D ≃ₗ[R] D) (x : D) :
    ((frameEquiv e).symm (W, A)).val x = e.symm (A x, W (A x)) := rfl

theorem range_assemble (W : D →ₗ[R] C) (A : D ≃ₗ[R] D) :
    LinearMap.range (assemble e W A.toLinearMap) =
      LinearMap.range (assemble e W LinearMap.id) := by
  apply Submodule.ext
  intro v
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨A x, rfl⟩
  · rintro ⟨x, rfl⟩
    refine ⟨A.symm x, ?_⟩
    change assemble e W LinearMap.id (A (A.symm x)) = _
    rw [LinearEquiv.apply_symm_apply]

theorem unique_assemble {W W' : D →ₗ[R] C} {A A' : D ≃ₗ[R] D}
    (h : assemble e W A.toLinearMap = assemble e W' A'.toLinearMap) :
    W = W' ∧ A = A' :=
  Prod.mk.inj ((frameEquiv e).symm.injective
    (show (frameEquiv e).symm (W, A) = (frameEquiv e).symm (W', A') from Subtype.ext h))

/-- The graph coordinate alone distinguishes the images of frames. -/
theorem range_assemble_iff (W W' : D →ₗ[R] C) (A A' : D ≃ₗ[R] D) :
    LinearMap.range (assemble e W A.toLinearMap) =
      LinearMap.range (assemble e W' A'.toLinearMap) ↔ W = W' := by
  rw [range_assemble, range_assemble]
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  apply LinearMap.ext
  intro x
  have hx : assemble e W LinearMap.id x ∈ LinearMap.range (assemble e W' LinearMap.id) := by
    rw [← h]
    exact ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := hx
  have hxy : y = x := by simpa using congrArg (p e) hy
  subst y
  simpa using congrArg (q e) hy.symm

variable (W : D →ₗ[R] C) (A : D ≃ₗ[R] D)

/-- The two variations are the change in the graph and the change in the frame. -/
def variationEquiv :
    ((D →ₗ[R] C) × (D →ₗ[R] D)) ≃ₗ[R] (D →ₗ[R] V) where
  toFun d := e.symm.toLinearMap.comp
    (d.2.prod (d.1.comp A.toLinearMap + W.comp d.2))
  invFun Y := ((((q e).comp Y - W.comp ((p e).comp Y)).comp A.symm.toLinearMap),
    (p e).comp Y)
  left_inv d := by
    apply Prod.ext
    · apply LinearMap.ext
      intro x
      simp [p, q]
    · apply LinearMap.ext
      intro x
      simp [p]
  right_inv Y := by
    apply LinearMap.ext
    intro x
    apply e.injective
    simp [p, q]
  map_add' d d' := by
    apply LinearMap.ext
    intro x
    apply e.injective
    simp [add_add_add_comm]
  map_smul' t d := by
    apply LinearMap.ext
    intro x
    apply e.injective
    simp [smul_add]

theorem variation_apply (dW : D →ₗ[R] C) (dA : D →ₗ[R] D) (x : D) :
    variationEquiv e W A (dW, dA) x = e.symm (dA x, dW (A x) + W (dA x)) := rfl

/-- The product rule is exact for a square-zero scalar. -/
theorem assemble_square_zero (dW : D →ₗ[R] C) (dA : D →ₗ[R] D) (t : R) (ht : t ^ 2 = 0) :
    assemble e (W + t • dW) (A.toLinearMap + t • dA) =
      assemble e W A.toLinearMap + t • variationEquiv e W A (dW, dA) := by
  apply LinearMap.ext
  intro x
  apply e.injective
  simp only [assemble_apply, variation_apply, LinearEquiv.apply_symm_apply,
    LinearMap.add_apply, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap, map_add, map_smul,
    smul_add, smul_smul, ← pow_two, ht, zero_smul, add_zero]
  apply Prod.ext
  · rfl
  · simp only [Prod.snd_add, Prod.smul_snd]
    module

end Schubert.GrassGraph
