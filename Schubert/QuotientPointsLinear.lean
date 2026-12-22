module

public import Schubert.GlobalPlane

@[expose] public section

/-! # Grassmannian points and a surjection of ambient modules

The inverse-image correspondence for submodules preserves finite
projective quotients of the prescribed rank. A containment between
Grassmannian points of equal quotient rank is necessarily equality.
-/

noncomputable section
namespace Schubert.Atlas
open Module LocalizedModule

variable {A V W : Type*} [CommRing A] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W] {n : ℕ}

attribute [local instance] Module.free_of_flat_of_isLocalRing

/-- A surjective map of the two quotients is bijective after localization
at every maximal ideal, hence bijective. -/
theorem grass_eq_of_le (P Q : Grassmannian A V n) (h : P.toSubmodule ≤ Q.toSubmodule) :
    P = Q := by
  let F := P.toSubmodule.mapQ Q.toSubmodule (LinearMap.id (R:=A)) h
  have sur : Function.Surjective F := by
    intro x
    obtain ⟨v,rfl⟩ := Q.toSubmodule.mkQ_surjective x
    exact ⟨P.toSubmodule.mkQ v,rfl⟩
  have bij : Function.Bijective F := by
    apply bijective_of_localized_maximal F
    intro m hm
    have q := (P.rankAtStalk_eq ⟨m,inferInstance⟩).trans
      (Q.rankAtStalk_eq ⟨m,inferInstance⟩).symm
    exact OrzechProperty.bijective_of_surjective_of_finrank_le (map m.primeCompl F)
      (map_surjective m.primeCompl F sur) q.le
  apply Grassmannian.ext
  refine le_antisymm h ?_
  intro x hx
  apply (Submodule.Quotient.mk_eq_zero _).mp
  apply bij.injective
  rw [map_zero]
  exact (Submodule.Quotient.mk_eq_zero _).mpr hx

def pullGrass (q : V →ₗ[A] W) (hq : Function.Surjective q)
    (N : Grassmannian A W n) : Grassmannian A V n := by
  let F := N.toSubmodule.mkQ.comp q
  have hF : Function.Surjective F := N.toSubmodule.mkQ_surjective.comp hq
  let e := F.quotKerEquivOfSurjective hF
  refine ⟨F.ker,Module.Finite.equiv e.symm,Module.Projective.of_equiv e.symm,?_⟩
  intro p
  rw [rankAtStalk_eq_of_equiv e,N.rankAtStalk_eq]

theorem pullGrass_submodule (q : V →ₗ[A] W) (hq : Function.Surjective q)
    (N : Grassmannian A W n) :
    (pullGrass q hq N).toSubmodule = N.toSubmodule.comap q := by
  change LinearMap.ker (N.toSubmodule.mkQ.comp q) = _
  rw [LinearMap.ker_comp,Submodule.ker_mkQ]

theorem pullGrass_injective (q : V →ₗ[A] W) (hq : Function.Surjective q) :
    Function.Injective (pullGrass (n:=n) q hq) := by
  intro P Q e
  have he := congrArg (fun N : Grassmannian A V n => N.toSubmodule.map q) e
  rw [pullGrass_submodule,pullGrass_submodule,Submodule.map_comap_eq_of_surjective hq,
    Submodule.map_comap_eq_of_surjective hq] at he
  exact Grassmannian.ext he

theorem pullGrass_range (q : V →ₗ[A] W) (hq : Function.Surjective q)
    (P : Grassmannian A V n) (h : q.ker ≤ P.toSubmodule) :
    ∃ N : Grassmannian A W n, pullGrass q hq N = P := by
  let S := P.toSubmodule.map q
  let F := S.mkQ.comp q
  have eq : F.ker = P.toSubmodule := by
    rw [LinearMap.ker_comp,Submodule.ker_mkQ,Submodule.comap_map_eq,sup_eq_left.mpr h]
  let e := (Submodule.quotEquivOfEq _ _ eq.symm).trans
    (F.quotKerEquivOfSurjective (S.mkQ_surjective.comp hq))
  have rank (p : PrimeSpectrum A) : rankAtStalk (R:=A) (W ⧸ S) p = n := by
    rw [rankAtStalk_eq_of_equiv e.symm,P.rankAtStalk_eq]
  let N : Grassmannian A W n := ⟨S, Module.Finite.equiv e, Module.Projective.of_equiv e, rank⟩
  exact ⟨N,Grassmannian.ext eq⟩

end Schubert.Atlas
