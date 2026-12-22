module

public import Schubert.LocalPoint
public import Schubert.FieldVelocity

@[expose] public section

/-! # Based maps from a polynomial local ring

We specify a K-algebra point by its map on constants and its reduction
on coordinate functions. The test algebra can have nilpotent elements.
-/

noncomputable section
namespace Schubert.Jet
open MvPolynomial
variable {K R σ : Type*} [Field K] [CommRing R] [Algebra K R]
  {x : σ → K} {I : Ideal (MvPolynomial σ K)}
  (hI : I ≤ RingHom.ker (evalK x).toRingHom) (ρ : R →ₐ[K] K)

/-- Based local ring points. Both conditions concern the actual ring map. -/
abbrev TestPoint :=
  {φ : LocalRingAt _ _ hI →+* R //
    (∀ c, φ (localMap _ _ hI (C c)) = algebraMap K R c) ∧
    ∀ i, ρ (φ (localMap _ _ hI (X i))) = x i}

def read (p : TestPoint hI ρ) (i : σ) : R :=
  p.val (localMap _ _ hI (X i))

theorem read_poly (p : TestPoint hI ρ) (f : MvPolynomial σ K) :
    p.val (localMap _ _ hI f) = aeval (read hI ρ p) f := by
  have eq : p.val.comp (localMap _ _ hI) =
      (aeval (read hI ρ p) : MvPolynomial σ K →ₐ[K] R).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · exact fun c => (p.property.1 c).trans (aeval_C _ _).symm
    · intro i
      change read hI ρ p i = aeval (read hI ρ p) (X i : MvPolynomial σ K)
      rw [aeval_X]
  exact DFunLike.congr_fun eq f

theorem read_injective : Function.Injective (read hI ρ) := by
  intro p q eq
  apply Subtype.ext
  apply local_ext _ _ hI
  intro f
  rw [read_poly, read_poly, eq]

theorem read_zero (p : TestPoint hI ρ) :
    I ≤ RingHom.ker (aeval (read hI ρ p) : MvPolynomial σ K →ₐ[K] R).toRingHom := by
  intro f h
  change aeval (read hI ρ p) f = 0
  have zero : localMap _ _ hI f = 0 := by
    unfold localMap
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr h, map_zero]
  rw [← read_poly,zero,map_zero]

theorem read_exists (hρ : ∀ r, ρ r ≠ 0 → IsUnit r) (u : σ → R)
    (red : ∀ i, ρ (u i) = x i)
    (zero : I ≤ RingHom.ker (aeval u : MvPolynomial σ K →ₐ[K] R).toRingHom) :
    ∃ p : TestPoint hI ρ, read hI ρ p = u := by
  have eq : ρ.comp (aeval u) = evalK x := by
    ext i
    simp [evalK,red]
  obtain ⟨φ,hφ,_⟩ := (local_lift_iff _ _ hI ρ.toRingHom hρ
    (aeval u : MvPolynomial σ K →ₐ[K] R).toRingHom
    (fun p => DFunLike.congr_fun eq p)).mp zero
  have hx (i : σ) : φ (localMap _ _ hI (X i)) = u i :=
    (hφ _).trans (aeval_X _ _)
  exact ⟨⟨φ,fun c => (hφ _).trans (aeval_C _ _),fun i => (congrArg ρ (hx i)).trans (red i)⟩,
    funext hx⟩

end Schubert.Jet
