module

public import ThreeGlobal.PairJet
public import ThreeGlobal.PairDomain
public import ThreeGlobal.MovingType

/-!
# Two ramified solutions force a singular ordered pair

One first jet moves just the first plane and another moves just the
second. Thus the local ring contains two elements incomparable under
divisibility. This is impossible in a regular one-dimensional domain.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Pair

open ThreePlane.Moving ThreePlane.Place ThreePlane.Cover
open scoped TensorProduct

variable {R S L : Type} [CommRing R] [CommRing S] [Algebra R S] [Field L] [Algebra R L]

abbrev Stalk (π ρ : S →ₐ[R] L) :=
  Localization.AtPrime (RingHom.ker (tensorPair π ρ).toRingHom)

private theorem lift_pair (π ρ : S →ₐ[R] L)
    (u v : S →ₐ[R] DualNumber L)
    (hu : ∀ s, (u s).fst = π s) (hv : ∀ s, (v s).fst = ρ s) :
    ∃ f : Stalk π ρ →+* DualNumber L, ∀ s t,
      f (algebraMap _ (Stalk π ρ) (s ⊗ₜ[R] t)) = u s * v t := by
  let q := tensorPair u v
  have h (x : S ⊗[R] S) : (q x).fst = tensorPair π ρ x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, TrivSqZeroExt.fst_add, hx, hy, map_add]
    | tmul s t => rw [tensorPair_tmul, TrivSqZeroExt.fst_mul, hu, hv, tensorPair_tmul]
  let P := RingHom.ker (tensorPair π ρ).toRingHom
  have units (w : P.primeCompl) : IsUnit (q.toRingHom w.val) := by
    apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    rw [isUnit_iff_ne_zero]
    exact (h w.val).trans_ne w.property
  exact ⟨IsLocalization.lift units, fun s t =>
    (IsLocalization.lift_eq units (s ⊗ₜ[R] t)).trans (tensorPair_tmul u v s t)⟩

variable [Module.Finite R S] [IsLocalRing R] [IsLocalHom (algebraMap R L)] [CharZero L]

/-- The two ramified points need not have different underlying residue
primes. The conclusion is about the original stalk before completion. -/
theorem incomparable (π ρ : S →ₐ[R] L)
    (hp : TangentPoint (AlgHom.liftEquiv R L S L π))
    (hr : TangentPoint (AlgHom.liftEquiv R L S L ρ)) :
    ∃ x y : Stalk π ρ, ¬ x ∣ y ∧ ¬ y ∣ x := by
  obtain ⟨u,s,hu,hps,ns⟩ := detected_jet π hp
  obtain ⟨v,t,hv,hrt,nt⟩ := detected_jet ρ hr
  let j := TrivSqZeroExt.inlAlgHom R L L
  obtain ⟨f,hf⟩ := lift_pair π ρ u (j.comp ρ) hu (fun _ => rfl)
  obtain ⟨g,hg⟩ := lift_pair π ρ (j.comp π) v (fun _ => rfl) hv
  refine ⟨algebraMap _ _ (s ⊗ₜ[R] (1 : S)), algebraMap _ _ ((1 : S) ⊗ₜ[R] t), ?_, ?_⟩
  · intro h
    have a := map_dvd g h
    rw [hg, hg, AlgHom.comp_apply, hps, map_zero, zero_mul, map_one, one_mul, zero_dvd_iff] at a
    exact nt a
  · intro h
    have a := map_dvd f h
    rw [hf, hf, AlgHom.comp_apply, hrt, map_zero, mul_zero, map_one, mul_one, zero_dvd_iff] at a
    exact ns a

end ThreePlane.Pair
