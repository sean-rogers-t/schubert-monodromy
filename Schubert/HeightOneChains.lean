module

public import Schubert.ThreeChain
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.RingHom.Flat

@[expose] public section

/-! # A local bound for the codimension of a point

Any strict two-step chain ending at the point first lifts to the stalk,
and then lifts by going down along a flat local map. If the resulting map
factors through a one-dimensional local ring, the images in that local
ring still form a strict chain, a contradiction.
-/

namespace Schubert.ThreePoints
open CategoryTheory AlgebraicGeometry IsLocalRing

universe u
variable {X : Scheme.{u}}

/-- Lift each given two-step specialization chain to the local scheme. -/
theorem lift_chain {x y z : X} (zy : z ⤳ y) (yx : y ⤳ x) :
    ∃ p q : Spec (X.presheaf.stalk x), p ⤳ q ∧
      X.fromSpecStalk x p = z ∧ X.fromSpecStalk x q = y := by
  obtain ⟨r,hr⟩ : z ∈ Set.range (X.fromSpecStalk y) := by
    rw [Scheme.range_fromSpecStalk]
    exact zy
  let j := Spec.map (X.presheaf.stalkSpecializes yx)
  have eq : j ≫ X.fromSpecStalk x = X.fromSpecStalk y :=
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk yx
  refine ⟨j r,j (closedPoint _),(specializes_closedPoint _).map j.continuous,?_,?_⟩
  · exact (congrArg (fun f : Spec (X.presheaf.stalk y) ⟶ X => f r) eq).trans hr
  · exact (congrArg (fun f : Spec (X.presheaf.stalk y) ⟶ X => f (closedPoint _)) eq).trans
      Scheme.fromSpecStalk_closedPoint

/-- A flat local extension of the stalk with a low-dimensional factorization
is enough to bound codimension, even without flatness of the latter map. -/
theorem coheight_le_of_flat_factor (x : X) {S A : CommRingCat.{u}}
    [IsLocalRing S] [IsLocalRing A] (i : X.presheaf.stalk x ⟶ S)
    (hi : i.hom.Flat) [IsLocalHom i.hom] (g : Spec S ⟶ Spec A) (f : Spec A ⟶ X)
    (eq : g ≫ f = Spec.map i ≫ X.fromSpecStalk x)
    (center : g (closedPoint S) = closedPoint A)
    (dim : (maximalIdeal A).height ≤ 1) : Order.coheight x ≤ 1 := by
  apply (Order.coheight_le_coe_iff (n := 1)).mpr
  intro y xy
  have max : IsMax y := by
    intro z yz
    by_contra h
    have zy := Scheme.le_iff_specializes.mp yz
    have yx := Scheme.le_iff_specializes.mp xy.le
    obtain ⟨p,q,pq,hp,hq⟩ := lift_chain zy yx
    have gen : GeneralizingMap (Spec.map i) := hi.generalizingMap_comap
    have sq : q ⤳ Spec.map i (closedPoint S) := by
      rw [Spec_closedPoint]
      exact specializes_closedPoint _
    obtain ⟨t,_,ht⟩ := gen sq
    obtain ⟨s,st,hs⟩ := gen (a := t) (b := p) (ht.symm ▸ pq)
    have image (r : Spec S) : f (g r) = X.fromSpecStalk x (Spec.map i r) :=
      congrArg (fun j : Spec S ⟶ X => j r) eq
    have ht' : f (g t) = y := by rw [image,ht,hq]
    have hs' : f (g s) = z := by rw [image,hs,hp]
    have hc : f (closedPoint A) = x := by
      have he : f (g (closedPoint S)) = x := by
        rw [image (closedPoint S),Spec_closedPoint,Scheme.fromSpecStalk_closedPoint]
      rwa [center] at he
    have two := coheight_of_chain (Y := Spec A) (st.map g.continuous)
      (specializes_closedPoint (g t))
      (fun e => h (le_of_eq (hs'.symm.trans ((congrArg f e).trans ht'))))
      (fun e => xy.ne' (ht'.symm.trans ((congrArg f e).trans hc)))
    rw [← idealHeight_eq_coheight A (closedPoint A)] at two
    exact (show ¬ (2 : ℕ∞) ≤ 1 from by norm_num) (two.trans dim)
  rw [Order.coheight_eq_zero.mpr max]
  exact zero_lt_one

end Schubert.ThreePoints
