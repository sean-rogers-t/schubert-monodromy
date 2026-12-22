module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Module

@[expose] public section

/-!
# The forgetful map in moving frames

The source records a graph matrix, marked-line coordinates and three
families of frame entries. The target keeps the resulting input frames.
The exact expansion in a scalar parameter identifies the linear term
without a differentiability assumption.
-/

namespace Schubert.FrameMap
open Matrix

/-- The parameters `((X, l), (v, G, B))` of a marked configuration. -/
abbrev Source (R α β : Type*) {ι : Type*} (d : ι → ℕ) :=
  (Matrix β α R × (∀ i, Fin (d i) → R)) ×
    ((ι → α → R) × (∀ i, Matrix α (Fin (d i)) R) × (∀ i, Matrix β (Fin (d i)) R))

/-- The coordinates `(D₀, W₀, G, D)` of the input frames. -/
abbrev Target (R α β : Type*) {ι : Type*} (d : ι → ℕ) :=
  (ι → β → R) ×
    ((ι → α → R) × (∀ i, Matrix α (Fin (d i)) R) × (∀ i, Matrix β (Fin (d i)) R))

variable {R α β ι : Type*} [CommRing R] {d : ι → ℕ}

/-- The upper part of the first frame column. -/
def w0 (z : Source R α β d) (i : ι) : α → R :=
  z.2.1 i + z.2.2.1 i *ᵥ z.1.2 i

/-- Its variation in the direction `dz`. -/
def dw0 (z dz : Source R α β d) (i : ι) : α → R :=
  dz.2.1 i + dz.2.2.1 i *ᵥ z.1.2 i + z.2.2.1 i *ᵥ dz.1.2 i

/-- The only quadratic term in the upper first column. -/
def qw0 (dz : Source R α β d) (i : ι) : α → R :=
  dz.2.2.1 i *ᵥ dz.1.2 i

theorem w0_expansion (z dz : Source R α β d) (t : R) (i : ι) :
    w0 (z + t • dz) i = w0 z i + t • dw0 z dz i + t ^ 2 • qw0 dz i := by
  simp only [w0, dw0, qw0, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, add_mulVec, mulVec_add, smul_mulVec, mulVec_smul]
  module

variable [Fintype α]

/-- Forget the graph and the marks, retaining the input frames. -/
def forget (z : Source R α β d) : Target R α β d :=
  ((fun i ↦ z.1.1 *ᵥ w0 z i + z.2.2.2 i *ᵥ z.1.2 i),
    w0 z, z.2.2.1, fun i ↦ z.1.1 * z.2.2.1 i + z.2.2.2 i)

/-- The product rule for all four parts of a target frame. -/
def lin (z dz : Source R α β d) : Target R α β d :=
  ((fun i ↦ dz.1.1 *ᵥ w0 z i + z.1.1 *ᵥ dw0 z dz i +
      dz.2.2.2 i *ᵥ z.1.2 i + z.2.2.2 i *ᵥ dz.1.2 i),
    dw0 z dz, dz.2.2.1, fun i ↦ dz.1.1 * z.2.2.1 i + z.1.1 * dz.2.2.1 i + dz.2.2.2 i)

/-- The first-order term is linear in the variation over the base ring. -/
def differential (z : Source R α β d) : Source R α β d →ₗ[R] Target R α β d where
  toFun := lin z
  map_add' x y := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl ?_))
    · funext i
      simp only [lin, dw0, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mulVec, mulVec_add]
      module
    · funext i
      simp only [lin, dw0, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mulVec, mulVec_add]
      module
    · funext i
      simp only [lin, Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.add_mul, Matrix.mul_add]
      module
  map_smul' c x := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl ?_))
    · funext i
      simp only [lin, dw0, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_mulVec,
        mulVec_add, mulVec_smul, smul_add, RingHom.id_apply]
    · funext i
      simp only [lin, dw0, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_mulVec,
        mulVec_smul, smul_add, RingHom.id_apply]
    · funext i
      simp only [lin, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Matrix.smul_mul,
        Matrix.mul_smul, smul_add, RingHom.id_apply]

@[simp] theorem differential_apply (z dz : Source R α β d) :
    differential z dz = lin z dz := rfl

/-- The quadratic coefficients of the moving input frames. -/
def quadratic (z dz : Source R α β d) : Target R α β d :=
  ((fun i ↦ dz.1.1 *ᵥ dw0 z dz i + z.1.1 *ᵥ qw0 dz i + dz.2.2.2 i *ᵥ dz.1.2 i),
    qw0 dz, 0, fun i ↦ dz.1.1 * dz.2.2.1 i)

/-- Only the lower first column has a cubic term. -/
def cubic (dz : Source R α β d) : Target R α β d :=
  ((fun i ↦ dz.1.1 *ᵥ qw0 dz i), 0, 0, 0)

/-- Exact expansion, including the terms of degree two and three. -/
theorem expansion (z dz : Source R α β d) (t : R) :
    forget (z + t • dz) =
      forget z + t • lin z dz + t ^ 2 • quadratic z dz + t ^ 3 • cubic dz := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext i
    simp only [forget, lin, quadratic, cubic, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, w0_expansion,
      add_mulVec, mulVec_add, smul_mulVec, mulVec_smul]
    module
  · funext i
    simp only [forget, lin, quadratic, cubic, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
      smul_zero, add_zero, w0_expansion]
  · simp only [forget, lin, quadratic, cubic, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero]
  · funext i
    simp only [forget, lin, quadratic, cubic, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
    module

/-- The chosen linear term leaves a remainder divisible by the square of
the parameter, with a single pair of coefficients for every scalar. -/
theorem first_order (z dz : Source R α β d) :
    ∃ b c : Target R α β d, ∀ t : R,
      forget (z + t • dz) = forget z + t • lin z dz + t ^ 2 • b + t ^ 3 • c :=
  ⟨quadratic z dz, cubic dz, expansion z dz⟩

/-- A square-zero parameter isolates the differential exactly. -/
theorem square_zero (z dz : Source R α β d) {t : R} (ht : t ^ 2 = 0) :
    forget (z + t • dz) = forget z + t • differential z dz := by
  rw [expansion, pow_succ t 2, ht, zero_mul, zero_smul, zero_smul, add_zero, add_zero,
    differential_apply]

end Schubert.FrameMap
