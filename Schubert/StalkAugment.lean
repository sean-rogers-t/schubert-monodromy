module

public import Schubert.StalkModel
public import Schubert.Naturality

@[expose] public section

/-! # Augmentation of a polynomial slice at its chosen point -/

noncomputable section
namespace Schubert.Stalk
open Schubert.Jet AlgebraicGeometry MvPolynomial

universe u
variable {K σ : Type u} [Field K] {v : σ → K} {I : Ideal (MvPolynomial σ K)}
    (hI : I ≤ RingHom.ker (evalK v).toRingHom)

abbrev Local := LocalRingAt _ _ hI

def scalar : K →+* Local hI := (localMap _ _ hI).comp C

abbrev algebra : Algebra K (Local hI) := (scalar hI).toAlgebra
attribute [local instance] algebra

theorem exists_augmentation :
    ∃ τ : Local hI →ₐ[K] K, (∀ r, τ r ≠ 0 → IsUnit r) ∧
      ∀ i, τ (localMap _ _ hI (X i)) = v i := by
  let E := Ideal.Quotient.lift I (evalK v).toRingHom (fun _ h => hI h)
  have : (RingHom.ker E).IsPrime := RingHom.ker_isPrime _
  obtain ⟨ρ,h,hu⟩ := Witness.residue_lift E
  have eq (p : MvPolynomial σ K) : ρ (localMap _ _ hI p) = evalK v p :=
    h (Ideal.Quotient.mk I p)
  refine ⟨{ρ with commutes' := ?_},hu,?_⟩
  · intro c
    exact (eq (C c)).trans ((evalK v).commutes c)
  · intro i
    exact (eq (X i)).trans (by simp [evalK])

def aug := (exists_augmentation hI).choose

theorem aug_unit : ∀ r, aug hI r ≠ 0 → IsUnit r :=
  (exists_augmentation hI).choose_spec.1

theorem aug_var (i : σ) : aug hI (localMap _ _ hI (X i)) = v i :=
  (exists_augmentation hI).choose_spec.2 i

instance aug_local : IsLocalHom (aug hI).toRingHom where
  map_nonunit r hr := aug_unit hI r hr.ne_zero

def generic : TestPoint (R:=Local hI) hI (aug hI) :=
  ⟨RingHom.id _,fun _ => rfl,aug_var hI⟩

variable {R : Type u} [CommRing R] [Algebra K R] (ρ : R →ₐ[K] K) (p : TestPoint hI ρ)

def specialize : Local hI →ₐ[K] R :=
  { p.val with commutes' := p.property.1 }

theorem specialize_aug : ρ.toRingHom.comp p.val = (aug hI).toRingHom := by
  apply local_ext _ _ hI
  have e : (ρ.toRingHom.comp p.val).comp (localMap _ _ hI) =
      (aug hI).toRingHom.comp (localMap _ _ hI) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change ρ (p.val (localMap _ _ hI (C c))) = aug hI (algebraMap K (Local hI) c)
      rw [p.property.1,ρ.commutes,(aug hI).commutes]
    · exact fun i => (p.property.2 i).trans (aug_var hI i).symm
  exact RingHom.congr_fun e

theorem generic_specialize :
    mapTestPoint (R:=Local hI) (aug hI) ρ (specialize hI ρ p)
      (RingHom.congr_fun (specialize_aug hI ρ p)) (generic hI) = p :=
  Subtype.ext rfl

end Schubert.Stalk
