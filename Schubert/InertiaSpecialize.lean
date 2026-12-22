module

public import Schubert.InertiaCollision
public import Schubert.InertiaOrbit
public import Schubert.InertiaLift

@[expose] public section

/-! # Specialization and the inertia action

Use one finite invariant cover over both normal domains. The orbit
lemma over the base lifts all points simultaneously to an orbit.
The same lemma over the source transports any two generic sheets
that specialize to the same geometric point. The transporting
automorphism preserves the specialization of *every* sheet.
-/

noncomputable section
namespace Schubert.Inertia

variable {R S C E Ω : Type*} [CommRing R] [CommRing S] [CommRing C] [IsDomain C]
  [Algebra R S] [Algebra R C] [Algebra S C] [IsScalarTower R S C]
  [FaithfulSMul S C] [Algebra.IsIntegral S C]
  [Finite (C ≃ₐ[R] C)] [Algebra.IsInvariant R C (C ≃ₐ[R] C)]
  [Finite (C ≃ₐ[S] C)] [Algebra.IsInvariant S C (C ≃ₐ[S] C)]
  [Field E] [Algebra R E] [IsAlgClosed E] [CharZero E]
  [Field Ω] [Algebra R Ω] [IsAlgClosed Ω] [CharZero Ω]

omit [Finite (C ≃ₐ[S] C)] [Algebra.IsInvariant S C (C ≃ₐ[S] C)] in
theorem lifts (j : C →ₐ[R] E) (f : S →ₐ[R] E) :
    ∃ σ : C ≃ₐ[R] C, ∀ s, f s = j (σ (algebraMap S C s)) := by
  obtain ⟨g,hg⟩ := lift C f.toRingHom
  obtain ⟨σ,hσ⟩ := orbit R g j.toRingHom (by
    intro r
    rw [IsScalarTower.algebraMap_apply R S C,hg,← IsScalarTower.algebraMap_apply R S C]
    exact (f.commutes r).trans (j.commutes r).symm)
  exact ⟨σ,fun s => (hg s).symm.trans (hσ _)⟩

omit [IsDomain C] [FaithfulSMul S C] [Algebra.IsIntegral S C]
  [Finite (C ≃ₐ[R] C)] [Algebra.IsInvariant R C (C ≃ₐ[R] C)] [IsAlgClosed Ω] in
theorem transport (ψ : C →ₐ[R] Ω) (a b : C ≃ₐ[R] C)
    (same : ∀ s, ψ (a (algebraMap S C s)) = ψ (b (algebraMap S C s))) :
    ∃ t : C ≃ₐ[R] C, (∀ c, ψ (t c) = ψ c) ∧
      ∀ s, t (a (algebraMap S C s)) = b (algebraMap S C s) := by
  obtain ⟨h,hh⟩ := orbit S (ψ.comp a.toAlgHom).toRingHom (ψ.comp b.toAlgHom).toRingHom same
  change ∀ x, ψ (a x) = ψ (b (h x)) at hh
  refine ⟨(a.symm.trans (h.restrictScalars R)).trans b,?_,?_⟩
  · intro c
    change ψ (b (h (a.symm c))) = ψ c
    rw [← hh,a.apply_symm_apply]
  · intro s
    change b (h (a.symm (a (algebraMap S C s)))) = b (algebraMap S C s)
    rw [a.symm_apply_apply,h.commutes]

/-- A simultaneous specialization of all generic sheets. Every
permutation of the ambient field extending the transporter carries
the chosen sheet to the desired one and preserves specialization. -/
theorem specialize (j : C →ₐ[R] E) (hj : Function.Injective j) (ψ : C →ₐ[R] Ω) :
    Finite (S →ₐ[R] E) ∧ ∃ p : (S →ₐ[R] E) → (S →ₐ[R] Ω), Function.Surjective p ∧
      ∀ f g, p f = p g → ∃ t : C ≃ₐ[R] C, ∀ σ : E ≃ₐ[R] E,
        (∀ c, σ (j c) = j (t c)) → σ.toAlgHom.comp f = g ∧
          ∀ h, p (σ.toAlgHom.comp h) = p h := by
  choose a ha using fun f : S →ₐ[R] E => lifts j f
  have fin : Finite (S →ₐ[R] E) := Finite.of_injective a (by
    intro f g e
    ext s
    rw [ha f,ha g,e])
  let emb := IsScalarTower.toAlgHom R S C
  let p (f : S →ₐ[R] E) := ψ.comp ((a f).toAlgHom.comp emb)
  have rep (f : S →ₐ[R] E) (u : C ≃ₐ[R] C)
      (hu : ∀ s, f s = j (u (algebraMap S C s))) (s : S) :
      p f s = ψ (u (algebraMap S C s)) :=
    congrArg ψ (hj ((ha f s).symm.trans (hu s)))
  refine ⟨fin,p,?_,?_⟩
  · intro f
    obtain ⟨u,hu⟩ := lifts ψ f
    refine ⟨j.comp (u.toAlgHom.comp emb),?_⟩
    ext s
    rw [rep _ u (fun _ => rfl),hu]
  · intro f g e
    obtain ⟨t,ht,hab⟩ := transport ψ (a f) (a g) (fun s => DFunLike.congr_fun e s)
    refine ⟨t,?_⟩
    intro σ hσ
    have all (h : S →ₐ[R] E) (s : S) :
        σ.toAlgHom.comp h s = j (((a h).trans t) (algebraMap S C s)) := by
      change σ (h s) = j (t (a h (algebraMap S C s)))
      rw [ha h,hσ]
    constructor
    · ext s
      rw [all,AlgEquiv.trans_apply,hab,← ha]
    · intro h
      ext s
      rw [rep _ _ (all h),AlgEquiv.trans_apply,ht]
      rfl

end Schubert.Inertia
