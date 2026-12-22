module

public import Schubert.GrassDescent

@[expose] public section

/-!
# Naturality of the Grassmannian chart points

Postcomposition with a homomorphism of based test algebras specializes
the solution matrix and the canonical input frames entry by entry. This
applies to both chart bijections, with no choice of new markings.
-/

noncomputable section
namespace Schubert.Jet
open MvPolynomial

variable {K R S σ : Type*} [Field K] [CommRing R] [CommRing S]
  [Algebra K R] [Algebra K S] {x : σ → K} {I : Ideal (MvPolynomial σ K)}
  {hI : I ≤ RingHom.ker (evalK x).toRingHom}
  (ρ : R →ₐ[K] K) (κ : S →ₐ[K] K) (φ : R →ₐ[K] S) (red : ∀ r, κ (φ r) = ρ r)

/-- Postcompose a based point with a homomorphism preserving the reductions. -/
def mapTestPoint (p : TestPoint hI ρ) : TestPoint hI κ := by
  refine ⟨φ.toRingHom.comp p.val, ?_, ?_⟩
  · intro c
    rw [RingHom.comp_apply, p.property.1]
    exact φ.commutes c
  · intro i
    exact (red _).trans (p.property.2 i)

@[simp] theorem mapTestPoint_val (p : TestPoint hI ρ) :
    (mapTestPoint ρ κ φ red p).val = φ.toRingHom.comp p.val := rfl

@[simp] theorem read_mapTestPoint (p : TestPoint hI ρ) (i : σ) :
    read hI κ (mapTestPoint ρ κ φ red p) i = φ (read hI ρ p i) := rfl

@[simp] theorem mapTestPoint_id (p : TestPoint hI ρ) :
    mapTestPoint ρ ρ (AlgHom.id K R) (fun _ => rfl) p = p := Subtype.ext rfl

theorem mapTestPoint_comp {T : Type*} [CommRing T] [Algebra K T] (η : T →ₐ[K] K)
    (ψ : S →ₐ[K] T) (red' : ∀ s, η (ψ s) = κ s) (p : TestPoint hI ρ) :
    mapTestPoint κ η ψ red' (mapTestPoint ρ κ φ red p) =
      mapTestPoint ρ η (ψ.comp φ) (fun r => (red' (φ r)).trans (red r)) p :=
  Subtype.ext rfl

end Schubert.Jet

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

theorem readTarget_map (p : TestPoint (targetI_le s z) ρ) :
    (readTarget s z κ n (mapTestPoint ρ κ φ red p)).val =
      targetMap φ.toRingHom (readTarget s z ρ n p).val := rfl

theorem readSource_map (p : TestPoint (sourceI_le s z) ρ) :
    (readSource s z κ n (mapTestPoint ρ κ φ red p)).val =
      sourceMap φ.toRingHom (readSource s z ρ n p).val := rfl

/-- The canonical frames of the input points specialize entrywise. -/
theorem targetPoints_map (p : TestPoint (targetI_le s z) ρ) :
    y (extendSplittings S s) (targetPoints s z κ n hκ (mapTestPoint ρ κ φ red p)).val =
      targetMap φ.toRingHom (y (extendSplittings R s) (targetPoints s z ρ n hρ p).val) := by
  change y _ (unframe s z κ (readTarget s z κ n _)).val =
    targetMap _ (y _ (unframe s z ρ (readTarget s z ρ n p)).val)
  rw [unframe_y, unframe_y, readTarget_map]

/-- The solution plane in graph coordinates specializes entrywise. -/
theorem sourcePoints_map_matrix (p : TestPoint (sourceI_le s z) ρ) :
    (sourcePoints s z κ n op hκ (mapTestPoint ρ κ φ red p)).val.1 =
      (sourcePoints s z ρ n op hρ p).val.1.map φ := rfl

/-- The canonical input frames attached to an incidence point specialize
by the same rule as the canonical frames on the target. -/
theorem sourcePoints_map_frames (p : TestPoint (sourceI_le s z) ρ) :
    y (extendSplittings S s) (sourcePoints s z κ n op hκ (mapTestPoint ρ κ φ red p)).val.2.val =
      targetMap φ.toRingHom
        (y (extendSplittings R s) (sourcePoints s z ρ n op hρ p).val.2.val) := by
  change y _ (unframe s z κ (output s z κ (readSource s z κ n _))).val =
    targetMap _ (y _ (unframe s z ρ (output s z ρ (readSource s z ρ n p))).val)
  rw [unframe_y, unframe_y]
  change forget (readSource s z κ n _).val = targetMap _ (forget (readSource s z ρ n p).val)
  rw [readSource_map, forget_sourceMap]

end Schubert.Descent
