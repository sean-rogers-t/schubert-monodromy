module

public import Schubert.FrameInputs
public import Schubert.Tangent
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

/-! # Intrinsic regularity of the incidence projection

A velocity of a plane H is a linear map H → V/H. A tuple of input
velocities lifts precisely when its restrictions to the intersections agree
with a single solution velocity after mapping to V/(H+Kᵢ). Here each
intersection is taken in full. On the line locus these are the marks.
-/

noncomputable section
namespace Schubert.Intrinsic
open FrameMap FrameInputs

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

abbrev Velocity (H : Submodule K V) := H →ₗ[K] V ⧸ H

def Regular (H : Submodule K V) (P : ι → Submodule K V) : Prop :=
  ∀ Y : ∀ i, Velocity (P i), ∃ T : Velocity H, ∀ i (x : V) (h : x ∈ H) (p : x ∈ P i),
    Submodule.factor (show H ≤ H ⊔ P i from le_sup_left) (T ⟨x,h⟩) =
    Submodule.factor (show P i ≤ H ⊔ P i from le_sup_right) (Y i ⟨x,p⟩)

def AmbientRegular (H : Submodule K V) (P : ι → Submodule K V) : Prop :=
  ∀ Y : ι → V →ₗ[K] V, ∃ T : V →ₗ[K] V, ∀ i (x : V), x ∈ H → x ∈ P i →
    Y i x - T x ∈ H ⊔ P i

abbrev Ambient (K α β : Type*) := (α → K) × (β → K)

variable {α β : Type*} {d : ι → ℕ}

def planes (y : Target K α β d) (i : ι) := LinearMap.range (frame y i)

def Fits (H : Submodule K (Ambient K α β)) (y dy : Target K α β d) : Prop :=
  ∃ T : Ambient K α β →ₗ[K] Ambient K α β, ∀ i c, frame y i c ∈ H →
    frame dy i c - T (frame y i c) ∈ H ⊔ planes y i

theorem frame_add (y w : Target K α β d) (i : ι) (c) :
    frame (y+w) i c = frame y i c + frame w i c := by
  rcases c with ⟨t,x⟩
  simp only [frame_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add,
    Matrix.add_mulVec,Prod.mk_add_mk]
  exact Prod.ext (add_add_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)

theorem frame_smul (s : K) (y : Target K α β d) (i : ι) (c) :
    frame (s • y) i c = s • frame y i c := by
  rcases c with ⟨t,x⟩
  simp only [frame_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_add,
    Matrix.smul_mulVec, Prod.smul_mk, smul_comm t s]

def allowed (H : Submodule K (Ambient K α β)) (y : Target K α β d) :
    Submodule K (Target K α β d) where
  carrier := {dy | Fits H y dy}
  zero_mem' := by
    refine ⟨0,fun i c _ => ?_⟩
    rcases c with ⟨t,x⟩
    simp [frame_apply]
    exact Submodule.zero_mem _
  add_mem' := by
    rintro a b ⟨P,hP⟩ ⟨Q,hQ⟩
    refine ⟨P+Q,fun i x hx => ?_⟩
    rw [frame_add,LinearMap.add_apply, add_sub_add_comm]
    exact Submodule.add_mem _ (hP i x hx) (hQ i x hx)
  smul_mem' := by
    rintro t a ⟨P,hP⟩
    refine ⟨t • P,fun i x hx => ?_⟩
    rw [frame_smul,LinearMap.smul_apply, ← smul_sub]
    exact Submodule.smul_mem _ t (hP i x hx)

def graph [Fintype α] (z : Source K α β d) :=
  LinearMap.range (ChartInputs.inc z.1.1.mulVecLin)

end Schubert.Intrinsic
