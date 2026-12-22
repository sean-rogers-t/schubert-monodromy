module

public import Schubert.BasedLift
public import Schubert.GrassDescent

@[expose] public section

/-! # Removing the graph-coordinate restriction on based points

These two functors of points use arbitrary Mathlib Grassmannian points
with prescribed reduction. No choice of basis of any lift occurs in
their definitions. The local incidence condition is the existence of
a common unimodular vector. Its equivalence with the usual maximal
minors in the chart is part of the proof.
-/

noncomputable section
namespace Schubert.Descent
open FrameMap GrassIncidence

variable {K R α β ι : Type*} [Field K] [CommRing R] [Algebra K R] [Fintype α] [Fintype β]
  {γ : ι → Type*} {a : ι → ℕ} [∀ i, Fintype (γ i)]
  (s : Splittings K α β (fun i => Fintype.card β - a i) γ) (z : SFrame K α β a)
  (ρ : R →ₐ[K] K)

/-- A family of arbitrary lifts of the given input subspaces. -/
abbrev InputLifts (γ : ι → Type*) [∀ i, Fintype (γ i)] :=
  {P : ∀ i, Plane R α β (Fintype.card (γ i)) //
    ∀ i, Reduces ρ (P i).toSubmodule (LinearMap.range (frameLin (forget z) i))}

/-- A lift of the solution together with incident lifts of the inputs. -/
abbrev IncidenceLifts (γ : ι → Type*) [∀ i, Fintype (γ i)] :=
  {p : Plane R α β (Fintype.card β) × InputLifts z ρ γ //
    Reduces ρ p.1.toSubmodule (H z.1.1).toSubmodule ∧
    ∀ i, MeetsLine p.1.toSubmodule (p.2.val i).toSubmodule}

/-- The projection on the actual Grassmannian points. -/
def forgetPlane (p : IncidenceLifts z ρ γ) : InputLifts z ρ γ := p.val.2

variable (n : Normalized s (forget z)) (op : OpenTail z.1.1 (forget z))
  (hρ : ∀ r, ρ r ≠ 0 → IsUnit r)

def toInputs (W : InputChart s z ρ) : InputLifts z ρ γ := by
  refine ⟨fun i => input (extendSplittings R s) i (W.val i),fun i => ?_⟩
  rw [input_toSubmodule]
  have h := reduces_frameLin ρ (y (extendSplittings R s) W.val) i
  rw [W.property] at h
  exact h

include n hρ in
theorem toInputs_bijective : Function.Bijective (toInputs s z ρ) := by
  constructor
  · intro W U he
    apply Subtype.ext
    funext i
    exact GrassGraph.point_injective (extendSplittings R s i) (Pi.basisFun R (γ i)) (congrArg (fun v => v.val i) he)
  · intro P
    let W₀ := coordinates s (forget z)
    have hy : y s W₀ = forget z := y_coordinates _ _ n
    have red (i : ι) : Reduces ρ (P.val i).toSubmodule (input s i (W₀ i)).toSubmodule := by
      rw [input_toSubmodule,hy]
      exact P.property i
    choose W he using fun i => lift_input ρ hρ s i (P.val i) (W₀ i) (red i)
    have hw : targetMap ρ.toRingHom (y (extendSplittings R s) W) = forget z := by
      apply Eq.trans _ hy
      apply (reduces_input ρ s W W₀).mp
      intro i
      rw [he]
      exact red i
    exact ⟨⟨W,hw⟩,Subtype.ext (funext he)⟩

def toIncidence (op : OpenTail z.1.1 (forget z)) (hρ : ∀ r, ρ r ≠ 0 → IsUnit r)
    (p : IncidenceChart s z ρ) : IncidenceLifts z ρ γ :=
  ⟨(H p.val.1,toInputs s z ρ p.val.2),
    (reduces_H ρ _ _).mpr p.property.1,
    (incidence_iff s z ρ op hρ _ _ p.property.1).mp p.property.2⟩

include n op hρ in
theorem toIncidence_bijective : Function.Bijective (toIncidence s z ρ op hρ) := by
  have ht := toInputs_bijective s z ρ n hρ
  constructor
  · intro p q he
    apply Subtype.ext
    exact Prod.ext (H_injective (congrArg (fun v => v.val.1) he))
      (ht.injective (congrArg (forgetPlane z ρ) he))
  · rintro ⟨⟨N,P⟩,red,meets⟩
    obtain ⟨X,rfl⟩ := lift_H ρ hρ N z.1.1 red
    obtain ⟨W,rfl⟩ := ht.surjective P
    have hx := (reduces_H ρ X z.1.1).mp red
    exact ⟨⟨(X,W),hx,(incidence_iff s z ρ op hρ X W hx).mpr meets⟩,rfl⟩

end Schubert.Descent
