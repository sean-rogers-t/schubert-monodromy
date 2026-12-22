module

public import Schubert.GrassField
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-! # The frame-quotient topology on the complex Grassmannian -/

noncomputable section
namespace Schubert.Analytic
open Module

variable {J V : Type*} [Fintype J] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {n : ℕ}

def planeRange (dim : Fintype.card J + n = finrank ℂ V)
    (F : (J → ℂ) →ₗ[ℂ] V) (hf : Function.Injective F) :
    Module.Grassmannian ℂ V n :=
  GrassField.ofSubmodule (LinearMap.range F) n (by
    rw [LinearMap.finrank_range_of_inj hf,finrank_pi]
    exact dim)

namespace Plane

abbrev D (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] (n : ℕ) :=
  Fin (finrank ℂ V - n) → ℂ

abbrev Frames (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] (n : ℕ) :=
  {f : D V n →L[ℂ] V // Function.Injective f ∧ n ≤ finrank ℂ V}

def span (F : Frames V n) : Module.Grassmannian ℂ V n :=
  planeRange (by rw [Fintype.card_fin,Nat.sub_add_cancel F.property.2])
    F.val.toLinearMap F.property.1

end Plane

instance planeTopology : TopologicalSpace (Module.Grassmannian ℂ V n) :=
  TopologicalSpace.coinduced (Plane.span (V:=V) (n:=n)) inferInstance

end Schubert.Analytic
