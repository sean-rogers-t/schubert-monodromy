module

public import ThreeGlobal.ExchangeIndependentTensor
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Extending embeddings determined on independent coordinates

Injectivity on the polynomial coordinates extends to an algebraic domain
over them. Two embeddings with algebraic ambient field over each image
then extend to an automorphism of that field.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Independent

open Set

variable {K L T ι : Type*} [Field K] [Field L] [Algebra K L] [CommRing T] [Algebra K T]

theorem algebraic_map {R S U V : Type*} [CommRing R] [CommRing S] [CommRing U] [CommRing V]
    [Algebra R U] [Algebra S V] (i : R →+* S) (f : U →+* V)
    (hi : Function.Injective i) (comm : ∀ r, f (algebraMap R U r) = algebraMap S V (i r))
    {x : U} (h : IsAlgebraic R x) : IsAlgebraic S (f x) := by
  obtain ⟨p,hp,hx⟩ := h
  refine ⟨p.map i,fun he => hp (Polynomial.map_injective i hi (he.trans (Polynomial.map_zero i).symm)),?_⟩
  have eq : (algebraMap S V).comp i = f.comp (algebraMap R U) := RingHom.ext fun r => (comm r).symm
  rw [Polynomial.aeval_def,Polynomial.eval₂_map,eq,← Polynomial.hom_eval₂,
    ← Polynomial.aeval_def,hx,map_zero]

theorem algebraic_mono {S U : Subalgebra K L} (h : S ≤ U) {z : L}
    (hz : IsAlgebraic S z) : IsAlgebraic U z :=
  algebraic_map (Subalgebra.inclusion h).toRingHom (RingHom.id L)
    (Subalgebra.inclusion_injective h) (fun _ => rfl) hz

/-- A map with algebraically independent coordinate images is injective if
the source is a domain algebraic over those coordinates. -/
theorem embedding_of_coordinates [NoZeroDivisors T] (f : T →ₐ[K] L) (a : ι → T)
    (hi : AlgebraicIndependent K (fun i => f (a i)))
    (ha : Algebra.IsAlgebraic (Algebra.adjoin K (range a)) T) :
    Function.Injective f := by
  let S := Algebra.adjoin K (range a)
  let _ : Algebra T L := f.toRingHom.toAlgebra
  let _ : Algebra S L := (f.comp S.val).toRingHom.toAlgebra
  have ht : IsScalarTower S T L := .of_algebraMap_eq fun _ => rfl
  have hn : Function.Injective (f.comp (MvPolynomial.aeval a)) := by
    rw [MvPolynomial.comp_aeval]
    exact hi
  refine @Algebra.IsAlgebraic.injective_tower_top S T _ L _ _ _ ha _ _ _ ht ?_
  intro p q
  change f p.val = f q.val → _
  have repr (s : S) : ∃ t : MvPolynomial ι K, MvPolynomial.aeval a t = s.val := by
    apply (MvPolynomial.aeval a).mem_range.mp
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact s.prop
  obtain ⟨u,hu⟩ := repr p
  obtain ⟨v,hv⟩ := repr q
  rw [← hu,← hv]
  intro e
  exact Subtype.ext (hu.symm.trans ((congrArg (MvPolynomial.aeval a) (hn e)).trans hv))

/-- Two copies of a domain in an algebraically closed field. If the field
is algebraic over each copy, the specified identification extends. -/
theorem extend_embeddings [IsAlgClosed L] {f g : T →ₐ[K] L}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (af : Algebra.IsAlgebraic f.range L) (ag : Algebra.IsAlgebraic g.range L) :
    ∃ τ : L ≃ₐ[K] L, ∀ z : T, τ (f z) = g z := by
  have : IsAlgClosure f.range L := ⟨inferInstance,af⟩
  have : IsAlgClosure g.range L := ⟨inferInstance,ag⟩
  let a := AlgEquiv.ofInjective f hf
  let b := AlgEquiv.ofInjective g hg
  let e := (a.symm.trans b).toRingEquiv
  let u := IsAlgClosure.equivOfEquiv L L e
  have eq (z : T) : u (f z) = g z := by
    have he : e (a z) = b z := congrArg b (a.symm_apply_apply z)
    change u (algebraMap f.range L (a z)) = _
    rw [show u (algebraMap f.range L (a z)) = _ from
      IsAlgClosure.equivOfEquiv_algebraMap L L e (a z),he]
    rfl
  have fixed (k : K) : u (algebraMap K L k) = algebraMap K L k := by
    simpa only [AlgHom.commutes] using eq (algebraMap K T k)
  refine ⟨{ u with map_smul' := fun k z => ?_ }, eq⟩
  change u (k • z) = k • u z
  rw [Algebra.smul_def,Algebra.smul_def,map_mul,fixed]

/-- An image containing a relative transcendence basis and the variables
of its base has algebraic ambient field. -/
theorem algebraic_over_image {κ : Type*} {x : ι → L} {y : κ → L}
    (hy : IsTranscendenceBasis (Algebra.adjoin K (range x)) y)
    {S : Subalgebra K L} (hx : ∀ i, x i ∈ S) (h : ∀ j, y j ∈ S) :
    Algebra.IsAlgebraic S L := by
  let X := Algebra.adjoin K (range x)
  let U := (Algebra.adjoin X (range y)).restrictScalars K
  have base : X ≤ S := Algebra.adjoin_le (by rintro _ ⟨i,rfl⟩; exact hx i)
  have le : U ≤ S := by
    intro z hz
    exact Algebra.adjoin_induction (R := X) (s := range y) (p := fun z _ => z ∈ S)
      (by rintro _ ⟨i,rfl⟩; exact h i) (fun t => base t.prop)
      (fun _ _ _ _ => S.add_mem) (fun _ _ _ _ => S.mul_mem) hz
  exact ⟨fun z => algebraic_mono le (hy.isAlgebraic.isAlgebraic z)⟩

end ThreePlane.Exchange.Independent
