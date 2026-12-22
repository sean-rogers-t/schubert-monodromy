module

public import Schubert.ThreePoints
public import Schubert.PrimitiveFiber
public import Mathlib.AlgebraicGeometry.Properties

@[expose] public section

/-!
# Codimension via a chain of three points

Test a local family on independent and principal-relation field points.
The separating equation comes from an affine open containing the local
image. Its cut cannot map to the generic image. Goodness of the cut
also prevents it from mapping to the bad closed image. Both inequalities
therefore remain strict downstairs.
-/

namespace Schubert.ThreePoints
open AlgebraicGeometry CategoryTheory Elimination

universe u
variable {k R τ : Type u} [Field k] [CommRing R] [IsLocalRing R] [Algebra k R]
  {Y : Scheme.{u}}

omit [IsLocalRing R] in
/-- An injective field evaluation points to a generalization of every prime. -/
theorem generalizes {E : Type u} [Field E] [Algebra k E] (φ : R →ₐ[k] E)
    (hinj : Function.Injective φ) (p : PrimeSpectrum R) :
    (Spec.map (CommRingCat.ofHom φ.toRingHom) (IsLocalRing.closedPoint E) :
      PrimeSpectrum R) ⤳ p := by
  apply (PrimeSpectrum.le_iff_specializes _ _).mp
  intro r hr
  have h : φ r = 0 := by
    by_contra h0
    exact hr (isUnit_iff_ne_zero.mpr h0)
  rw [hinj (h.trans (map_zero φ).symm)]
  exact p.asIdeal.zero_mem

/-- Mathlib orders scheme points by specialization, so the length of a
strict chain ending at a point is a lower bound for its coheight. -/
theorem coheight_of_chain {a b c : Y} (ab : a ⤳ b) (bc : b ⤳ c)
    (h₁ : a ≠ b) (h₂ : b ≠ c) : 2 ≤ Order.coheight c := by
  have ba : b < a := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr ab)
    (fun h => h₁ (ab.antisymm (Scheme.le_iff_specializes.mp h)).eq)
  have cb : c < b := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr bc)
    (fun h => h₂ (bc.antisymm (Scheme.le_iff_specializes.mp h)).eq)
  have h : 1 ≤ Order.coheight b :=
    (show 1 ≤ Order.coheight a + 1 by simp).trans (Order.coheight_add_one_le ba)
  exact (show 2 ≤ Order.coheight b + 1 from add_le_add_left h 1).trans
    (Order.coheight_add_one_le cb)

/-- A local family in which every nonunit is killed by a good principal
evaluation forces a bad closed image to have codimension at least two. -/
theorem coheight_two (g : Spec ↧R ⟶ Y) (x : τ → R) (U : Y.Opens)
    (hgood : ∀ (E : Type u) [Field E] [Algebra k E] (φ : R →ₐ[k] E),
      Principal k (fun i => φ (x i)) →
      g (Spec.map (CommRingCat.ofHom φ.toRingHom) (IsLocalRing.closedPoint E)) ∈ U)
    (hgen : ∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (φ : R →ₐ[k] E),
      Function.Injective φ ∧ AlgebraicIndependent k (fun i => φ (x i)))
    (hcut : ∀ r : R, ¬ IsUnit r →
      ∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (φ : R →ₐ[k] E),
        φ r = 0 ∧ Principal k (fun i => φ (x i)))
    (hbad : g (IsLocalRing.closedPoint R) ∉ U) :
    2 ≤ Order.coheight (g (IsLocalRing.closedPoint R)) := by
  obtain ⟨F,_,_,f,hf,ind⟩ := hgen
  let η : PrimeSpectrum R :=
    Spec.map (CommRingCat.ofHom f.toRingHom) (IsLocalRing.closedPoint F)
  let π := IsLocalRing.closedPoint R
  have hη : g η ∈ U := hgood F f (principal_independent ind)
  have diff : g η ≠ g π := fun eq => hbad (eq ▸ hη)
  obtain ⟨r,_,hr,avoid⟩ := separate g η π (generalizes f hf π) diff
  obtain ⟨E,_,_,φ,hφ,hp⟩ := hcut r hr
  let q : PrimeSpectrum R :=
    Spec.map (CommRingCat.ofHom φ.toRingHom) (IsLocalRing.closedPoint E)
  have rq : r ∈ q.asIdeal := by
    change φ r ∈ (IsLocalRing.closedPoint E).asIdeal
    rw [hφ]
    exact Ideal.zero_mem _
  have good : g q ∈ U := hgood E φ hp
  exact coheight_of_chain ((generalizes f hf q).map g.continuous)
    ((IsLocalRing.specializes_closedPoint q).map g.continuous)
    (avoid q rq).symm (fun eq => hbad (eq ▸ good))

end Schubert.ThreePoints
