import ThreeGlobal

/-! Public consumer. The reductions are followed by the witness,
the fixed field theorem and the two symmetric actions. -/

open ThreePlane ThreePlane.Bridge ThreePlane.Place

#check schubert_parametrized
#check incidence_normal_trait
#check incidence_finite_flat
#check incidence_branch_iff_nonreduced
#check incidence_count
#check nonreduced_iff_drop
#check monodromy_of_nonreduced
#check incidence_equivariant
#check ThreePlane.Bridge.global_transitive
#check ThreePlane.Place.transitive
#check ThreePlane.Place.onto
#check ThreePlane.Place.specializes
#print ThreePlane.Place.Inertial
#print ThreePlane.Place.divisorialInertia
#print ThreePlane.Place.Small
#check every_inertia
#check prime_nonreduced
#print ThreePlane.Place.DenseInertia
#check symmetric_of_density

#print axioms ThreePlane.Bridge.incidence_branch_iff_nonreduced
#print axioms ThreePlane.Bridge.nonreduced_iff_drop
#print axioms ThreePlane.Bridge.monodromy_of_nonreduced
#print axioms ThreePlane.Place.transitive
#print axioms ThreePlane.Place.every_inertia
#print axioms ThreePlane.Place.prime_nonreduced
#print axioms ThreePlane.Place.symmetric_of_density
#check ThreePlane.Place.fixed_dense
#check ThreePlane.Place.symmetric_of_fixed_field
#print axioms ThreePlane.Place.fixed_dense
#print axioms ThreePlane.Place.symmetric_of_fixed_field

-- The existing reductions with the exact scaling estimate as an input.
#check absolute_orbit
#check restrict_inertial_iff
#check fixed_iff_separation
#check local_integral_derivative
#check affine_integral_derivative
#check polynomial_affine_stability
#check mixed_descent
#check scaled_vanishing
#print InfinityTest
#check fixed_of_infinity
#check symmetric_of_infinity
#print axioms ThreePlane.Place.restrict_inertial_iff
#print axioms ThreePlane.Place.polynomial_affine_stability
#print axioms ThreePlane.Place.symmetric_of_infinity


-- Check every part of the witness and the unconditional application.
#check Scale.b_separation
#check Scale.pole_bound
#check Scale.orbit_witness
#check Scale.separation
#check Scale.separation_minpoly
#check Scale.scaled_derivations
#check dvr_integral_derivative
#check infinity_test_of_injective
#check infinity_test
#check fixed_by_divisorial_inertia
#check flag_inertia_dense
#print ThreePlane.Frame.Shape
#print ThreePlane.Frame.Solution
#print ThreePlane.Frame.geometricAction
#print ThreePlane.Bridge.incidenceAction
#check schubert_symmetric
#check inertia_specialization
#check nonreduced_divisor_iff
#print axioms ThreePlane.Place.dvr_integral_derivative
#print axioms ThreePlane.Place.Scale.separation
#print axioms ThreePlane.Place.Scale.separation_minpoly
#print axioms ThreePlane.Place.infinity_test_of_injective
#print axioms ThreePlane.Place.infinity_test
#print axioms ThreePlane.Place.fixed_by_divisorial_inertia
#print axioms ThreePlane.Place.flag_inertia_dense
#print axioms ThreePlane.Place.schubert_symmetric
#print axioms ThreePlane.Place.nonreduced_divisor_iff

/-! Downstream audit. Expand the geometry and require simultaneous realization
on subspaces and scheme points. This file is a consumer of the library. -/

open Module ThreePlane ThreePlane.Frame ThreePlane.Bridge ThreePlane.Place
open AlgebraicGeometry CategoryTheory

namespace ActionAudit
noncomputable section
variable {K ι : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ}

abbrev Planes (K : Type) [Field K] (n m : ℕ) (a : ι → Fin k → ℕ) :=
  {P : Submodule (Generic K ι n) (Fin n → Generic K ι n) //
    finrank (Generic K ι n) P = k ∧ ∀ i j, j.val + 1 ≤
      finrank (Generic K ι n) ↥(P ⊓ Submodule.span (Generic K ι n)
        ((geometricCell K ι n i) '' {l | l.val < m + (j.val + 1) - a i j}))}

abbrev Lifts (K : Type) [Field K] (n m : ℕ) (a : ι → Fin k → ℕ) :=
  {p : Spec ↧(Generic K ι n) ⟶ SchubertIncidence K n m a //
    p ≫ schubertMap K n m a =
      Spec.map (CommRingCat.ofHom (algebraMap (CellRing K ι n) (Generic K ι n)))}

omit [CharZero K] [IsAlgClosed K] [Fintype ι] in
theorem entries (i : ι) (j r : Fin n) :
    geometricCell K ι n i j r =
      if h : j < r then algebraMap (CellRing K ι n) (Generic K ι n)
        (MvPolynomial.X ⟨(i,j,r),h⟩) else if j = r then 1 else 0 := by
  rw [geometricCell,cellFrame,basisOfColumns_coe,lower]
  split
  next h =>
    rw [IsScalarTower.algebraMap_apply (CellRing K ι n) (CellField K ι n)]
    exact cellOver_strict _ _ ⟨(i,j,r),h⟩
  next => rfl

/-- Under the natural identification the same field automorphism realizes
both permutations, even when we expand the solution inequalities and the two
actions. Empty solution sets are handled separately in this check. -/
theorem simultaneous
    (hn : n = k + m) (hr : ∀ i, Antitone (a i)) (hb : ∀ i j, a i j ≤ m)
    (ha : ∑ i, ∑ j, a i j = k*m) (hk : k ≤ 3) :
    ∃ e : Lifts K n m a ≃ Planes K n m a,
      Finite (Planes K n m a) ∧ Finite (Lifts K n m a) ∧
      (0 < Nat.card (Lifts K n m a) ↔ ∃ P, Solution (geometricCell K ι n) a m P) ∧
      ∀ p : Equiv.Perm (Planes K n m a), ∃ σ : Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n,
        (∀ P x, x ∈ (p P).val ↔ (fun j => σ.symm (x j)) ∈ P.val) ∧
        ∀ y, (e.symm (p (e y))).val = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ y.val := by
  have shape : Shape a n m := ⟨hn,hr,hb,ha⟩
  let e : Lifts K n m a ≃ Planes K n m a := fieldLifts (generic_rows K n m a) hn
  have hf : Finite (Planes K n m a) := (geometric_cell_finite K shape).1
  refine ⟨e, hf, e.finite_iff.mpr hf, ?_, ?_⟩
  · rw [Nat.card_congr e,Nat.card_pos_iff]
    exact ⟨fun ⟨⟨P⟩,_⟩ => ⟨P.val,P.property⟩, fun ⟨P,h⟩ => ⟨⟨⟨P,h⟩⟩,hf⟩⟩
  intro p
  have hs : Function.Surjective (geometricAction K n m a) := by
    by_cases h : ∃ P, Solution (geometricCell K ι n) a m P
    · exact (schubert_symmetric shape hk h).1
    · exact fun q => ⟨1, Equiv.Perm.ext fun P => (h ⟨P.val,P.property⟩).elim⟩
  obtain ⟨σ,hσ⟩ := hs p
  refine ⟨σ,fun P x => ?_,fun y => ?_⟩
  · rw [← hσ]
    exact mem_conjugatePlane σ P.val x
  · have he : e (incidenceAction K n m a σ y) = p (e y) :=
      (incidence_equivariant K a hn σ y).trans (by rw [hσ]; rfl)
    rw [← he, Equiv.symm_apply_apply]
    rfl

/-- Formal nonemptiness check. A single full rectangle prescribes the
k-plane in the flag, including the boundary cases k = 0 and m = 0. -/
theorem full_rectangle (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    (k m : ℕ) (hk : k ≤ 3) :
    let a : Unit → Fin k → ℕ := fun _ _ => m
    0 < Nat.card (Lifts K (k+m) m a) ∧
      Function.Surjective (geometricAction K (k+m) m a) ∧
      Function.Surjective (incidenceAction K (k+m) m a) := by
  intro a
  let g := geometricCell K Unit (k+m) ()
  let H := flag g k
  have shape : Shape a (k+m) m := ⟨rfl,fun _ _ _ _ => le_rfl,fun _ _ => le_rfl, by simp [a]⟩
  have h : Solution (geometricCell K Unit (k+m)) a m H := by
    refine ⟨(flag_dim g k).trans (min_eq_left (by omega)),fun i j => ?_⟩
    have sub : H ⊓ steps (geometricCell K Unit (k+m)) a m i j = flag g (j.val+1) := by
      change flag g k ⊓ flag g (m + (j.val + 1) - m) = flag g (j.val + 1)
      rw [Nat.add_sub_cancel_left,inf_eq_right.mpr (flag_mono g j.isLt)]
    rw [sub,flag_dim]
    omega
  obtain ⟨_,_,_,he,_⟩ := simultaneous (K := K) shape.size shape.rows shape.bound shape.area hk
  exact ⟨he.mpr ⟨H,h⟩,schubert_symmetric shape hk ⟨H,h⟩⟩

#print axioms full_rectangle
#print axioms simultaneous
#print axioms entries
end
end ActionAudit
