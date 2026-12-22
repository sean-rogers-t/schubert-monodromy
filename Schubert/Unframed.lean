module

public import Schubert.RingFrames
public import Schubert.Determinantal

@[expose] public section

/-! # The unmarked, determinantal Grassmannian incidence

No markings, auxiliary frames, or open-tail assumptions occur in the
definition of the based incidence chart. The open-tail condition on the
residue point suffices for every lift. The defining equations here are
the maximal minors of the map from each input plane to the quotient by
the proposed solution.
-/

noncomputable section
namespace Schubert.Descent
open Jet FrameMap GrassIncidence MvPolynomial

variable {K R α β ι : Type*} [Field K] [CommRing R] [Algebra K R] [Fintype α] [Fintype β]
  {γ : ι → Type*} {a : ι → ℕ} [∀ i, Fintype (γ i)]
  (s : Splittings K α β (fun i => Fintype.card β - a i) γ) (z : SFrame K α β a)
  (ρ : R →ₐ[K] K)

/-- Based input planes, in their Grassmannian graph charts. -/
abbrev InputChart :=
  {W : Coordinates R (fun i => Fintype.card β - a i) γ //
    targetMap ρ.toRingHom (y (extendSplittings R s) W) = forget z}

/-- Unmarked incidence with its full determinantal equations. -/
abbrev IncidenceChart :=
  {p : Matrix β α R × InputChart s z ρ //
    p.1.map ρ = z.1.1 ∧ MaximalMinorsVanish p.1 (y (extendSplittings R s) p.2.val)}

/-- The actual projection on graph coordinates of the Grassmannians. -/
def projection (p : IncidenceChart s z ρ) : InputChart s z ρ := p.val.2

variable (op : OpenTail z.1.1 (forget z)) (hρ : ∀ r, ρ r ≠ 0 → IsUnit r)

include op hρ in
theorem incidence_iff (M : Matrix β α R) (W : InputChart s z ρ)
    (red : M.map ρ = z.1.1) :
    MaximalMinorsVanish M (y (extendSplittings R s) W.val) ↔
      ∀ i, MeetsLine (H M).toSubmodule
        (input (extendSplittings R s) i (W.val i)).toSubmodule := by
  have lift := openTail_lift ρ hρ M (y (extendSplittings R s) W.val)
    (by rw [red,W.property]; exact op)
  exact (meetsChart_iff_maximalMinorsVanish _ _ lift).symm.trans (meetsChart_iff _ _ _)

/-- Remove the normalized frame in each input chart. -/
def unframe (F : BasedTarget s z ρ) : InputChart s z ρ :=
  ⟨coordinates (extendSplittings R s) F.val, by
    rw [y_coordinates _ _ F.property.2]
    exact F.property.1⟩

theorem unframe_y (F : BasedTarget s z ρ) :
    y (extendSplittings R s) (unframe s z ρ F).val = F.val :=
  y_coordinates _ _ F.property.2

theorem unframe_bijective : Function.Bijective (unframe s z ρ) := by
  constructor
  · intro F G he
    apply Subtype.ext
    rw [← unframe_y s z ρ F,← unframe_y s z ρ G,he]
  · intro W
    exact ⟨⟨y _ W.val,W.property,normalized_y _ _⟩,Subtype.ext (coordinates_y _ _)⟩

def output (w : BasedSource s z ρ) : BasedTarget s z ρ :=
  ⟨forget w.val,by rw [← forget_sourceMap,w.property.1],w.property.2⟩

/-- Send a solution of the normalized equations to the unmarked chart. -/
def unmark (w : BasedSource s z ρ) : IncidenceChart s z ρ := by
  refine ⟨⟨w.val.1.1,unframe s z ρ (output s z ρ w)⟩,?_,?_⟩
  · exact congrArg (fun v => v.1.1) w.property.1
  · change MaximalMinorsVanish w.val.1.1 (y _ (unframe s z ρ (output s z ρ w)).val)
    rw [unframe_y]
    exact (incident_forget w.val).meetsChart.maximalMinorsVanish

include op hρ in
theorem unmark_bijective : Function.Bijective (unmark s z ρ) := by
  have lift (M : Matrix β α R) (W : InputChart s z ρ) (red : M.map ρ = z.1.1) :
      OpenTail M (y (extendSplittings R s) W.val) :=
    openTail_lift ρ hρ _ _ (by rw [red,W.property]; exact op)
  constructor
  · intro w v he
    have hx : w.val.1.1 = v.val.1.1 := congrArg (fun q => q.val.1) he
    have hf : forget w.val = forget v.val := congrArg Subtype.val
      ((unframe_bijective s z ρ).injective (congrArg (projection s z ρ) he) :
        output s z ρ w = output s z ρ v)
    have l := lift _ (projection s z ρ (unmark s z ρ v)) (unmark s z ρ v).property.1
    change OpenTail v.val.1.1 (y _ (unframe s z ρ (output s z ρ v)).val) at l
    rw [unframe_y] at l
    have uniq := (meetsChart_iff_existsUnique _ _ l).mp (incident_forget v.val).meetsChart
    exact Subtype.ext (uniq.unique ⟨hf,hx⟩ ⟨rfl,rfl⟩)
  · rintro ⟨⟨M,W⟩,red,minors⟩
    have l := lift M W red
    obtain ⟨w,hf,hx⟩ := ((meetsChart_iff_existsUnique _ _ l).mp
      ((meetsChart_iff_maximalMinorsVanish _ _ l).mpr minors)).exists
    have uniq := (meetsChart_iff_existsUnique _ _ op).mp (incident_forget z).meetsChart
    have rz : sourceMap ρ.toRingHom w = z := by
      apply uniq.unique _ ⟨rfl,rfl⟩
      refine ⟨by rw [forget_sourceMap,hf,W.property],?_⟩
      change w.1.1.map ρ = z.1.1
      rw [hx]
      exact red
    have nz : Normalized (extendSplittings R s) (forget w) := by rw [hf]; exact normalized_y _ _
    refine ⟨⟨w,rz,nz⟩,Subtype.ext (Prod.ext hx (Subtype.ext ?_))⟩
    change coordinates (extendSplittings R s) (forget w) = W.val
    rw [hf,coordinates_y]

end Schubert.Descent
