module

public import Schubert.PlaneGluePatch
public import Mathlib.RingTheory.LocalProperties.FinitePresentation

@[expose] public section

/-! # Zariski descent of quotient Grassmannian points on affine tests

Finite presentation descends from the principal cover. The free locus
then detects projectivity, and the ranks descend by scalar extension.
Neither submodule nor quotient needs a global basis.
-/

noncomputable section
namespace Schubert.Atlas
open Module Descent TensorProduct

universe u

variable {R : Type u} [CommRing R] {J : Type*} (f : J → R)
  (span : Ideal.span (Set.range f) = ⊤)
include span

private theorem covers_spec (p : PrimeSpectrum R) :
    ∃ i, p ∈ PrimeSpectrum.basicOpen (f i) := by
  by_contra! H
  have h : Ideal.span (Set.range f) ≤ p.asIdeal := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact not_not.mp (fun h => H i ((PrimeSpectrum.mem_basicOpen _ _).mpr h))
  exact p.isPrime.ne_top (top_unique (span ▸ h))

private theorem local_projective {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (h : ∀ i, Projective (Localization.Away (f i)) (Localization.Away (f i) ⊗[R] M)) :
    Projective R M := by
  have localP (i : J) : Projective (Localization.Away (f i)) (LocalizedModule.Away (f i) M) := by
    have := h i
    exact Projective.of_equiv (LocalizedModule.equivTensorProduct (.powers (f i)) M).symm
  have fp : FinitePresentation R M := by
    apply FinitePresentation.of_localizationSpan (Set.range f) span
    rintro ⟨_,i,rfl⟩
    have := localP i
    exact finitePresentation_of_projective _ _
  apply freeLocus_eq_univ_iff.mp
  apply Set.eq_univ_iff_forall.mpr
  intro p
  obtain ⟨i,hi⟩ := covers_spec f span p
  exact basicOpen_subset_freeLocus_iff.mpr (localP i) hi

private theorem local_rank {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Projective R M] {n : ℕ}
    (h : ∀ i (p : PrimeSpectrum (Localization.Away (f i))),
      rankAtStalk (Localization.Away (f i) ⊗[R] M) p = n) (p : PrimeSpectrum R) :
    rankAtStalk M p = n := by
  obtain ⟨i,hi⟩ := covers_spec f span p
  obtain ⟨q,rfl⟩ := (show p ∈ Set.range
      (PrimeSpectrum.comap (algebraMap R (Localization.Away (f i)))) from by
    rw [PrimeSpectrum.localization_away_comap_range _ (f i)]
    exact hi)
  exact (rankAtStalk_baseChange q (M:=M)).symm.trans (h i q)

omit span in
/-- A compatible family of quotient Grassmannian points on a finite
principal cover comes from exactly one point over the base ring. -/
theorem plane_glue {α β : Type*} [Fintype α] [Fintype β] {n : ℕ}
    (R : Type u) [CommRing R] {J : Type*} [Finite J] (f : J → R)
    (span : Ideal.span (Set.range f) = ⊤)
    (P : ∀ j, Plane (Localization.Away (f j)) α β n)
    (compat : ∀ i j (S : Type u) [CommRing S]
      (a : Localization.Away (f i) →+* S) (b : Localization.Away (f j) →+* S),
      a.comp (algebraMap R _) = b.comp (algebraMap R _) → mapPlane a (P i) = mapPlane b (P j)) :
    ∃! Q : Plane R α β n, ∀ i, mapPlane (algebraMap R (Localization.Away (f i))) Q = P i := by
  classical
  let M := gluedSubmodule f P
  let V := ((α → R) × (β → R)) ⧸ M
  let e := fun i => (Submodule.quotEquivOfEq _ _ (gluedSubmodule_localize f P compat i).symm).trans
    (ambientQuotient (Localization.Away (f i)) M)
  have proj : Projective R V := local_projective f span (fun i => Projective.of_equiv (e i))
  have rk : ∀ p, rankAtStalk (R:=R) V p = n := by
    apply local_rank f span
    intro i p
    rw [← rankAtStalk_eq_of_equiv (e i)]
    exact (P i).rankAtStalk_eq p
  let Q : Plane R α β n := ⟨M,inferInstance,proj,rk⟩
  have hQ (i) : mapPlane (algebraMap R (Localization.Away (f i))) Q = P i :=
    Grassmannian.ext (gluedSubmodule_localize f P compat i)
  exact ⟨Q,hQ,fun Q' h' => plane_ext_cover f span fun i => (h' i).trans (hQ i).symm⟩

end Schubert.Atlas
