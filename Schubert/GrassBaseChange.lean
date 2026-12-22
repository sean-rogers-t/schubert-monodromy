module

public import Schubert.DescentTheorem
public import Schubert.BaseSpan

@[expose] public section

/-! # Naturality on Grassmannian submodules

Along a map of based test algebras the image subspace is the span over
the new algebra of the old subspace. This applies simultaneously to the
solution and all inputs.
-/

noncomputable section
namespace Schubert.Descent
open Jet FrameMap GrassIncidence

variable {K R S α β ι : Type*} [Field K] [CommRing R] [CommRing S]
  [Algebra K R] [Algebra K S] [Fintype α] [Fintype β] [Fintype ι]
  {γ : ι → Type*} {a : ι → ℕ} [∀ i, Fintype (γ i)]
  (s : Splittings K α β (fun i => Fintype.card β - a i) γ) (z : SFrame K α β a)
  [DecidableEq (TgtIdx α β a)] (ρ : R →ₐ[K] K) (κ : S →ₐ[K] K)
  (φ : R →ₐ[K] S) (red : ∀ r, κ (φ r) = ρ r)
  (n : Normalized s (forget z)) (op : OpenTail z.1.1 (forget z))
  (hρ : ∀ r, ρ r ≠ 0 → IsUnit r) (hκ : ∀ t, κ t ≠ 0 → IsUnit t)

theorem inputs_natural (p : TestPoint (targetI_le s z) ρ) (i : ι) :
    Extends φ.toRingHom ((inputs s z ρ n hρ p).val i).toSubmodule
      ((inputs s z κ n hκ (mapTestPoint ρ κ φ red p)).val i).toSubmodule := by
  change Extends _ (input (extendSplittings R s) i ((targetPoints s z ρ n hρ p).val i)).toSubmodule
    (input (extendSplittings S s) i
      ((targetPoints s z κ n hκ (mapTestPoint ρ κ φ red p)).val i)).toSubmodule
  rw [input_toSubmodule,input_toSubmodule,targetPoints_map]
  exact extends_frameLin _ _ _

theorem incidence_natural (p : TestPoint (sourceI_le s z) ρ) :
    Extends φ.toRingHom (incidence s z ρ n op hρ p).val.1.toSubmodule
      (incidence s z κ n op hκ (mapTestPoint ρ κ φ red p)).val.1.toSubmodule ∧
    ∀ i, Extends φ.toRingHom ((incidence s z ρ n op hρ p).val.2.val i).toSubmodule
      ((incidence s z κ n op hκ (mapTestPoint ρ κ φ red p)).val.2.val i).toSubmodule := by
  constructor
  · change Extends _ (H (sourcePoints s z ρ n op hρ p).val.1).toSubmodule
      (H (sourcePoints s z κ n op hκ (mapTestPoint ρ κ φ red p)).val.1).toSubmodule
    rw [sourcePoints_map_matrix]
    exact extends_H _ _
  · intro i
    change Extends _ (input (extendSplittings R s) i
      ((sourcePoints s z ρ n op hρ p).val.2.val i)).toSubmodule
      (input (extendSplittings S s) i
        ((sourcePoints s z κ n op hκ (mapTestPoint ρ κ φ red p)).val.2.val i)).toSubmodule
    rw [input_toSubmodule,input_toSubmodule,sourcePoints_map_frames]
    exact extends_frameLin _ _ _

end Schubert.Descent
