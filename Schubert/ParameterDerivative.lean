module

public import Schubert.FiberStalkParameters
public import Mathlib.RingTheory.Smooth.Field

@[expose] public section

/-!
# A derivation detecting a parameter on a smooth affine open

At the prime in question, the residue field is formally smooth over
the ground field. Thus the conormal of the residue map injects into
the specialized differential module. Projectivity of the affine
differentials then gives a derivation defined on the entire affine ring,
nonvanishing on the given first-order element at the chosen point.
-/

noncomputable section
namespace Schubert.Parameter
open IsLocalRing TensorProduct KaehlerDifferential

variable (k : Type*) [Field k] {A L : Type*} [CommRing A] [CommRing L] [IsLocalRing L]
    [Algebra k A] [Algebra k L] [Algebra A L] [IsScalarTower k A L]

theorem nonzero_differential [Algebra.FormallySmooth k L] [Algebra.FormallySmooth k (ResidueField L)]
    (a : L) (ha : a ∈ maximalIdeal L) (ha₂ : a ∉ maximalIdeal L ^ 2) :
    (1 : ResidueField L) ⊗ₜ[L] (D k L a) ≠ 0 := by
  let R := ResidueField L
  let J := RingHom.ker (algebraMap L R)
  have hj : J = maximalIdeal L := ker_residue
  have inj : Function.Injective (kerCotangentToTensor k L R) :=
    (Algebra.FormallySmooth.kerCotangentToTensor_injective_iff residue_surjective).mpr inferInstance
  let r : J := ⟨a,hj.symm ▸ ha⟩
  intro h
  have hz : J.toCotangent r = 0 := inj (h.trans (map_zero _).symm)
  have m : a ∈ J ^ 2 := (J.toCotangent_eq_zero r).mp hz
  exact ha₂ (hj ▸ m)

theorem detecting_derivation [Algebra.FormallySmooth k A] [Algebra.FormallySmooth k L]
    [Algebra.FormallySmooth k (ResidueField L)]
    (a : A) (ha : algebraMap A L a ∈ maximalIdeal L)
    (ha₂ : algebraMap A L a ∉ maximalIdeal L ^ 2) :
    ∃ δ : Derivation k A A, IsUnit (algebraMap A L (δ a)) := by
  classical
  let M := KaehlerDifferential k A
  let F := Finsupp.linearCombination A (id : M → M)
  obtain ⟨s,hs⟩ := Module.projective_lifting_property F LinearMap.id
    (Finsupp.linearCombination_surjective A Function.surjective_id)
  let u := D k A a
  have hu : (s u).sum (fun i t => t • i) = u := DFunLike.congr_fun hs u
  by_contra! bad
  apply nonzero_differential k _ ha ha₂
  rw [← map_D k k A L]
  change (1 : ResidueField L) ⊗ₜ[L] (KaehlerDifferential.map k k A L u) = 0
  rw [← hu,Finsupp.sum,map_sum,TensorProduct.tmul_sum]
  apply Finset.sum_eq_zero
  intro i _
  let d : Derivation k A A := ((FunLike.evalLinearMap A (M →₀ A) i).comp s).compDer (D k A)
  have z : residue L (algebraMap A L (s u i)) = 0 :=
    (residue_eq_zero_iff _).mpr (bad d)
  rw [map_smul,← IsScalarTower.algebraMap_smul L (s u i) (KaehlerDifferential.map k k A L i),
    ← TensorProduct.smul_tmul,Algebra.smul_def,ResidueField.algebraMap_eq,z,zero_mul,
    TensorProduct.zero_tmul]

theorem detecting_on_affine [CharZero k] [Algebra.Smooth k A]
    (M : Submonoid A) [IsLocalization M L]
    (a : A) (ha : algebraMap A L a ∈ maximalIdeal L)
    (ha₂ : algebraMap A L a ∉ maximalIdeal L ^ 2) :
    ∃ δ : Derivation k A A, IsUnit (algebraMap A L (δ a)) := by
  have : Algebra.FormallySmooth A L := Algebra.FormallySmooth.of_isLocalization M
  have : Algebra.FormallySmooth k L := Algebra.FormallySmooth.comp k A L
  have : Algebra.EssFiniteType A L := Algebra.EssFiniteType.of_isLocalization L M
  have : Algebra.EssFiniteType k L := Algebra.EssFiniteType.comp k A L
  have : Algebra.EssFiniteType k (ResidueField L) := Algebra.EssFiniteType.comp k L _
  exact detecting_derivation k a ha ha₂

end Schubert.Parameter
