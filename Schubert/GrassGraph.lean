module

public import Mathlib.RingTheory.Grassmannian
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section

/-!
# The graph chart on a Grassmannian over a ring

Fix a splitting of the ambient module into a domain and a finite free
complement. The quotient by the graph identifies with the complement,
so the Grassmannian index is the size of a basis of the complement.
Projecting the graph to the domain recovers its parametrization. The
same construction reads chart coordinates from any frame whose first
projection is bijective.
-/

noncomputable section
namespace Schubert.GrassGraph

variable {R D C V A γ : Type*} [CommRing R] [AddCommGroup D] [Module R D]
  [AddCommGroup C] [Module R C] [AddCommGroup V] [Module R V]
  [AddCommGroup A] [Module R A] (e : V ≃ₗ[R] D × C)

/-- Projection to the first summand in the chosen splitting. -/
def proj : V →ₗ[R] D := (LinearMap.fst R D C).comp e.toLinearMap

/-- Projection to the complementary summand. -/
def vert : V →ₗ[R] C := (LinearMap.snd R D C).comp e.toLinearMap

theorem proj_apply (v : V) : proj e v = (e v).1 := rfl

theorem vert_apply (v : V) : vert e v = (e v).2 := rfl

/-- The inclusion of the graph into the original ambient module. -/
def incl (W : D →ₗ[R] C) : D →ₗ[R] V :=
  e.symm.toLinearMap.comp (LinearMap.id.prod W)

theorem incl_apply (W : D →ₗ[R] C) (x : D) : incl e W x = e.symm (x, W x) := rfl

@[simp] theorem proj_incl (W : D →ₗ[R] C) (x : D) : proj e (incl e W x) = x := by
  rw [proj_apply, incl_apply, e.apply_symm_apply]

@[simp] theorem vert_incl (W : D →ₗ[R] C) (x : D) : vert e (incl e W x) = W x := by
  rw [vert_apply, incl_apply, e.apply_symm_apply]

theorem incl_injective (W : D →ₗ[R] C) : Function.Injective (incl e W) :=
  Function.LeftInverse.injective (proj_incl e W)

/-- Membership in the graph is the equality of the second coordinate
with the value of the graph map on the first coordinate. -/
theorem mem_range_incl (W : D →ₗ[R] C) (v : V) :
    v ∈ LinearMap.range (incl e W) ↔ vert e v = W (proj e v) := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [vert_incl, proj_incl]
  · intro h
    refine ⟨proj e v, e.injective ?_⟩
    rw [incl_apply, e.apply_symm_apply]
    exact Prod.ext rfl h.symm

/-- Projection to the complement along the graph. -/
def residual (W : D →ₗ[R] C) : V →ₗ[R] C := vert e - W.comp (proj e)

theorem range_incl (W : D →ₗ[R] C) :
    LinearMap.range (incl e W) = LinearMap.ker (residual e W) := by
  apply Submodule.ext
  intro v
  rw [mem_range_incl, LinearMap.mem_ker, residual, LinearMap.sub_apply,
    LinearMap.comp_apply, sub_eq_zero]

theorem residual_surjective (W : D →ₗ[R] C) : Function.Surjective (residual e W) := by
  intro c
  refine ⟨e.symm (0, c), ?_⟩
  rw [residual, LinearMap.sub_apply, LinearMap.comp_apply, proj_apply, vert_apply,
    e.apply_symm_apply]
  simp

/-- The quotient of the ambient module by the graph is free whenever
the complement is free. -/
def quotientEquiv (W : D →ₗ[R] C) : (V ⧸ LinearMap.range (incl e W)) ≃ₗ[R] C :=
  (Submodule.quotEquivOfEq _ _ (range_incl e W)).trans
    ((residual e W).quotKerEquivOfSurjective (residual_surjective e W))

@[simp] theorem quotientEquiv_mk (W : D →ₗ[R] C) (v : V) :
    quotientEquiv e W (Submodule.Quotient.mk v) = vert e v - W (proj e v) := by
  rw [quotientEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

variable [Fintype γ] (b : Module.Basis γ R C)

/-- A graph gives a Grassmannian point of quotient rank `Fintype.card γ`. -/
def point (W : D →ₗ[R] C) : Module.Grassmannian R V (Fintype.card γ) where
  toSubmodule := LinearMap.range (incl e W)
  finite_quotient := Module.Finite.of_basis (b.map (quotientEquiv e W).symm)
  projective_quotient := by
    have := Module.Free.of_basis (b.map (quotientEquiv e W).symm)
    infer_instance
  rankAtStalk_eq p := by
    have := p.nontrivial
    let basis := b.map (quotientEquiv e W).symm
    have := Module.Free.of_basis basis
    rw [Module.rankAtStalk_eq_finrank_of_free]
    exact Module.finrank_eq_card_basis basis

@[simp] theorem point_toSubmodule (W : D →ₗ[R] C) :
    (point e b W).toSubmodule = LinearMap.range (incl e W) := rfl

theorem mem_point (W : D →ₗ[R] C) (v : V) :
    v ∈ (point e b W).toSubmodule ↔ vert e v = W (proj e v) :=
  mem_range_incl e W v

/-- First projection restricted to the graph, with inverse the graph inclusion. -/
def projectionEquiv (W : D →ₗ[R] C) : (point e b W).toSubmodule ≃ₗ[R] D where
  toLinearMap := (proj e).comp (point e b W).toSubmodule.subtype
  invFun x := ⟨incl e W x, ⟨x, rfl⟩⟩
  left_inv v := by
    apply Subtype.ext
    change incl e W (proj e v.val) = v.val
    obtain ⟨x, hx⟩ := v.property
    rw [← hx, proj_incl]
  right_inv := proj_incl e W

@[simp] theorem projectionEquiv_apply (W : D →ₗ[R] C) (v : (point e b W).toSubmodule) :
    projectionEquiv e b W v = proj e v.val := rfl

@[simp] theorem projectionEquiv_symm_apply (W : D →ₗ[R] C) (x : D) :
    ((projectionEquiv e b W).symm x).val = incl e W x := rfl

theorem projection_bijective (W : D →ₗ[R] C) :
    Function.Bijective ((proj e).comp (point e b W).toSubmodule.subtype) :=
  (projectionEquiv e b W).bijective

theorem point_injective : Function.Injective (point e b) := by
  intro W U h
  apply LinearMap.ext
  intro x
  have hx : incl e W x ∈ (point e b U).toSubmodule := by
    rw [← h]
    exact ⟨x, rfl⟩
  simpa only [vert_incl, proj_incl] using (mem_point e b U _).mp hx

/-- The chart coordinate of a frame with invertible first projection. -/
def ofFrame (F : A →ₗ[R] V) (h : Function.Bijective ((proj e).comp F)) : D →ₗ[R] C :=
  (vert e).comp (F.comp (LinearEquiv.ofBijective ((proj e).comp F) h).symm.toLinearMap)

theorem ofFrame_apply (F : A →ₗ[R] V) (h : Function.Bijective ((proj e).comp F)) (x : A) :
    ofFrame e F h (proj e (F x)) = vert e (F x) := by
  let u := LinearEquiv.ofBijective ((proj e).comp F) h
  change vert e (F (u.symm (u x))) = _
  rw [u.symm_apply_apply]

theorem incl_ofFrame (F : A →ₗ[R] V) (h : Function.Bijective ((proj e).comp F)) (x : A) :
    incl e (ofFrame e F h) (proj e (F x)) = F x := by
  apply e.injective
  rw [incl_apply, ofFrame_apply, e.apply_symm_apply]
  rfl

/-- Passing from a frame to its chart coordinate preserves its image. -/
theorem point_ofFrame_toSubmodule (F : A →ₗ[R] V)
    (h : Function.Bijective ((proj e).comp F)) :
    (point e b (ofFrame e F h)).toSubmodule = LinearMap.range F := by
  rw [point_toSubmodule]
  apply Submodule.ext
  intro v
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨u, rfl⟩ := h.surjective x
    exact ⟨u, (incl_ofFrame e F h u).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨_, incl_ofFrame e F h u⟩

/-- The graph chart is exactly the locus where first projection on the
represented submodule is bijective. -/
def equiv : (D →ₗ[R] C) ≃
    {N : Module.Grassmannian R V (Fintype.card γ) //
      Function.Bijective ((proj e).comp N.toSubmodule.subtype)} where
  toFun W := ⟨point e b W, projection_bijective e b W⟩
  invFun N := ofFrame e N.val.toSubmodule.subtype N.property
  left_inv W := by
    apply point_injective e b
    apply Module.Grassmannian.ext
    exact (point_ofFrame_toSubmodule e b _ (projection_bijective e b W)).trans
      (Submodule.range_subtype _)
  right_inv N := by
    apply Subtype.ext
    apply Module.Grassmannian.ext
    exact (point_ofFrame_toSubmodule e b _ N.property).trans (Submodule.range_subtype _)

@[simp] theorem equiv_apply (W : D →ₗ[R] C) : (equiv e b W).val = point e b W := rfl

end Schubert.GrassGraph
