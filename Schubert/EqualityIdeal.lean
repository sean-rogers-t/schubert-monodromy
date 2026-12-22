module

public import Schubert.GlobalProjection

@[expose] public section

/-! # Equations for the diagonal of the marked incidence functor

For one containment, pair every vector of the first family with every
functional annihilating the second. The ideal of values cuts out the
containment after arbitrary base change. A splitting of the quotient
proves sufficiency without any hypothesis of flatness.
-/

noncomputable section
namespace Schubert.Global
open Module Descent TensorProduct

universe u

variable {R S α β ι : Type*} [CommRing R] [CommRing S]
  [Fintype α] [Fintype β] {m n : ℕ} {c : ι → ℕ}

private theorem functional_base [Algebra R S] (g : ((α → R) × (β → R)) →ₗ[R] R) :
    ∃ G : ((α → S) × (β → S)) →ₗ[S] S, ∀ x,
      G (mapAmbient (algebraMap R S) x) = algebraMap R S (g x) := by
  classical
  let e := ambientTensor R S α β
  let G := (AlgebraTensorModule.rid R S S).toLinearMap.comp
    ((g.baseChange S).comp e.symm.toLinearMap)
  refine ⟨G,fun x => ?_⟩
  change (AlgebraTensorModule.rid R S S) (g.baseChange S
    (e.symm (mapAmbient (algebraMap R S) x))) = _
  rw [← ambientTensor_one, show ambientTensor R S α β = e from rfl,
    e.symm_apply_apply, LinearMap.baseChange_tmul]
  simp [Algebra.smul_def]

def containmentIdeal (M : Plane R α β m) (N : Plane R α β n) : Ideal R :=
  Ideal.span {a | ∃ x ∈ M.toSubmodule, ∃ g : ((α → R) × (β → R)) →ₗ[R] R,
    (∀ y ∈ N.toSubmodule, g y = 0) ∧ g x = a}

theorem containmentIdeal_iff (M : Plane R α β m) (N : Plane R α β n) (φ : R →+* S) :
    containmentIdeal M N ≤ RingHom.ker φ ↔
      (mapPlane φ M).toSubmodule ≤ (mapPlane φ N).toSubmodule := by
  rw [containmentIdeal,Ideal.span_le]
  constructor
  · intro h
    obtain ⟨s,hs⟩ := N.toSubmodule.mkQ.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr N.toSubmodule.mkQ_surjective)
    let A := s.comp N.toSubmodule.mkQ
    have zero (v) (hv : v ∈ N.toSubmodule) : A v = 0 := by
      have eq : N.toSubmodule.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hv
      rw [show A v = s (N.toSubmodule.mkQ v) from rfl,eq,map_zero]
    change Submodule.span S (mapAmbient (α:=α) (β:=β) φ '' (M.toSubmodule : Set _)) ≤
      Submodule.span S (mapAmbient (α:=α) (β:=β) φ '' (N.toSubmodule : Set _))
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    have v : x - A x ∈ N.toSubmodule := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change N.toSubmodule.mkQ (x - s (N.toSubmodule.mkQ x)) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr (DFunLike.congr_fun hs _).symm
    have kill (g : ((α → R) × (β → R)) →ₗ[R] R) : φ (g (A x)) = 0 :=
      h ⟨x,hx,g.comp A,fun y hy => by rw [LinearMap.comp_apply,zero y hy,map_zero],rfl⟩
    apply Submodule.subset_span
    refine ⟨x-A x,v,Prod.ext ?_ ?_⟩
    · funext i
      change φ (x.1 i - (A x).1 i) = φ (x.1 i)
      rw [map_sub,show φ ((A x).1 i) = 0 from
        kill ((LinearMap.proj i).comp (LinearMap.fst R _ _)),sub_zero]
    · funext j
      change φ (x.2 j - (A x).2 j) = φ (x.2 j)
      rw [map_sub,show φ ((A x).2 j) = 0 from
        kill ((LinearMap.proj j).comp (LinearMap.snd R _ _)),sub_zero]
  · rintro le _ ⟨x,hx,g,hg,rfl⟩
    let : Algebra R S := φ.toAlgebra
    obtain ⟨G,hG⟩ := functional_base (S:=S) g
    have eq (v) : G (mapAmbient φ v) = φ (g v) := hG v
    have ker : (mapPlane φ N).toSubmodule ≤ LinearMap.ker G := by
      change Submodule.span S (mapAmbient (α:=α) (β:=β) φ '' (N.toSubmodule : Set _)) ≤ _
      apply Submodule.span_le.mpr
      rintro _ ⟨y,hy,rfl⟩
      exact (eq y).trans (by rw [hg y hy,map_zero])
    have mem : mapAmbient φ x ∈ (mapPlane φ M).toSubmodule := by
      change mapAmbient φ x ∈ Submodule.span S (mapAmbient (α:=α) (β:=β) φ '' (M.toSubmodule : Set _))
      exact Submodule.subset_span ⟨x,hx,rfl⟩
    exact (eq x).symm.trans (ker (le mem))

/-- The equations for equality of two subbundles in a fixed trivial bundle. -/
def planeEqualityIdeal (M N : Plane R α β n) : Ideal R :=
  containmentIdeal M N ⊔ containmentIdeal N M

theorem planeEqualityIdeal_iff (M N : Plane R α β n) (φ : R →+* S) :
    planeEqualityIdeal M N ≤ RingHom.ker φ ↔ mapPlane φ M = mapPlane φ N := by
  rw [planeEqualityIdeal,sup_le_iff,containmentIdeal_iff,containmentIdeal_iff]
  exact ⟨fun h => Grassmannian.ext (le_antisymm h.1 h.2), fun h => by rw [h]; exact ⟨le_rfl,le_rfl⟩⟩

theorem plane_equality_ideal (M N : Plane R α β n) :
    ∃ I : Ideal R, ∀ (S : Type u) [CommRing S] (φ : R →+* S),
      I ≤ RingHom.ker φ ↔ mapPlane φ M = mapPlane φ N :=
  ⟨planeEqualityIdeal M N,fun _ _ φ => planeEqualityIdeal_iff M N φ⟩

def inputEqualityIdeal (a b : Inputs R α β c) : Ideal R :=
  ⨆ i, planeEqualityIdeal (a i) (b i)

theorem inputEqualityIdeal_iff (a b : Inputs R α β c) (φ : R →+* S) :
    inputEqualityIdeal a b ≤ RingHom.ker φ ↔ mapInputs φ a = mapInputs φ b := by
  rw [inputEqualityIdeal,iSup_le_iff,funext_iff]
  exact forall_congr' fun i => planeEqualityIdeal_iff _ _ _

theorem input_equality_ideal (a b : Inputs R α β c) :
    ∃ I : Ideal R, ∀ (S : Type u) [CommRing S] (φ : R →+* S),
      I ≤ RingHom.ker φ ↔ mapInputs φ a = mapInputs φ b :=
  ⟨inputEqualityIdeal a b,fun _ _ φ => inputEqualityIdeal_iff a b φ⟩

def totalEqualityIdeal (a b : Total R α β c) : Ideal R :=
  inputEqualityIdeal a.1 b.1 ⊔ planeEqualityIdeal a.2.1 b.2.1 ⊔
    ⨆ i, planeEqualityIdeal (a.2.2 i).val (b.2.2 i).val

theorem totalEqualityIdeal_iff (a b : Total R α β c) (φ : R →+* S) :
    totalEqualityIdeal a b ≤ RingHom.ker φ ↔ mapTotal φ a = mapTotal φ b := by
  rw [totalEqualityIdeal,sup_le_iff,sup_le_iff,inputEqualityIdeal_iff,
    planeEqualityIdeal_iff,iSup_le_iff]
  simp only [planeEqualityIdeal_iff]
  exact ⟨fun h => total_ext h.1.1 h.1.2 h.2, fun h =>
    ⟨⟨congrArg Sigma.fst h,congrArg (fun t => t.2.1) h⟩,
      fun i => congrArg (fun t => (t.2.2 i).val) h⟩⟩

/-- The diagonal condition for arbitrary families is cut out by one ideal. -/
theorem total_equality_ideal (a b : Total R α β c) :
    ∃ I : Ideal R, ∀ (S : Type u) [CommRing S] (φ : R →+* S),
      I ≤ RingHom.ker φ ↔ mapTotal φ a = mapTotal φ b :=
  ⟨totalEqualityIdeal a b,fun _ _ φ => totalEqualityIdeal_iff a b φ⟩

end Schubert.Global
