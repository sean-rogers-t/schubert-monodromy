module

public import Schubert.SpreadDoubleBase

@[expose] public section

/-! # Spreading a finite collection of congruences -/

noncomputable section
namespace Schubert.SpreadDouble
open IsLocalRing AlgebraicGeometry CategoryTheory Stalk FiberStalk Parameter

universe u
variable {X Y : Scheme.{u}} {U : X.Opens} {V : Y.Opens}
    (f : X ⟶ Y) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (le : U ≤ f ⁻¹ᵁ V)
    {η : X} (h : η ∈ U) (sur : Function.Surjective (f.residueFieldMap η).hom)
    (a : Γ(X,U)) (gen : maximalIdeal (X.presheaf.stalk η) = Ideal.span {germ h a})

def Congruence {x : X} (hx : x ∈ U) (u : Γ(X,U)) : Prop :=
  let g := (f.appLE V U le).hom
  ∃ (b s : Γ(Y,V)) (c d : Γ(X,U)), IsUnit (germ hx c) ∧ IsUnit (germ hx (g s)) ∧
      c * (g s * u - g b) = a*d

include hU hV gen sur in
theorem at_generic (u : Γ(X,U)) : Congruence f le a h u := by
  let L := (X.presheaf.stalk η).carrier
  let P := (Y.presheaf.stalk (f η)).carrier
  have h' : f η ∈ V := le h
  let : Algebra Γ(X,U) L := (germ h).toAlgebra
  let : Algebra Γ(Y,V) P := (germ h').toAlgebra
  let M := (hU.primeIdealOf ⟨η,h⟩).asIdeal.primeCompl
  let N := (hV.primeIdealOf ⟨f η,h'⟩).asIdeal.primeCompl
  have : IsLocalization M L := hU.isLocalization_stalk ⟨η,h⟩
  have : IsLocalization N P := hV.isLocalization_stalk ⟨f η,h'⟩
  refine clear_ratio (L:=L) (P:=P) M N (f.appLE V U le).hom (f.stalkMap η).hom
    (germ_app f le h) a gen u ?_
  obtain ⟨t,ht⟩ := sur (residue L (germ h u))
  obtain ⟨b,rfl⟩ := residue_surjective (R:=P) t
  refine ⟨b,?_⟩
  rw [← residue_eq_zero_iff,map_sub,sub_eq_zero]
  exact ht.symm

include hU hV gen sur in
theorem finitely_many (t : Finset Γ(X,U)) :
    ∃ W : X.Opens, η ∈ W ∧ ∀ x : X, x ∈ W → ∀ hx : x ∈ U, ∀ u ∈ t,
      Congruence f le a hx u := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨⊤,trivial,by simp⟩
  | @insert u s _ ih =>
    obtain ⟨W,hW,all⟩ := ih
    obtain ⟨b,t,c,d,hc,ht,eq⟩ := at_generic f hU hV le h sur a gen u
    refine ⟨W ⊓ (X.basicOpen c ⊓ X.basicOpen ((f.appLE V U le).hom t)),
      ⟨hW,(X.mem_basicOpen _ _ h).mpr hc,(X.mem_basicOpen _ _ h).mpr ht⟩,?_⟩
    intro x hx hxu v hv
    rcases Finset.mem_insert.mp hv with rfl|hs
    · exact ⟨b,t,c,d,(X.mem_basicOpen _ _ hxu).mp hx.2.1,
        (X.mem_basicOpen _ _ hxu).mp hx.2.2,eq⟩
    · exact all x hx.1 hxu v hs

end Schubert.SpreadDouble
