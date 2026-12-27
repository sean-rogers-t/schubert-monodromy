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
    (ha : ∑ i, ∑ j, a i j = k*m) (hk : min k (n-k) ≤ 3) :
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
    · exact (schubert_symmetric_min shape hk h).1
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
    (k m : ℕ) (hk : min k m ≤ 3) :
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
  obtain ⟨_,_,_,he,_⟩ := simultaneous (K := K) shape.size shape.rows shape.bound shape.area (by simpa using hk)
  exact ⟨he.mpr ⟨H,h⟩,schubert_symmetric_min shape (by simpa using hk) ⟨H,h⟩⟩

#print axioms full_rectangle
#print axioms simultaneous
#print axioms entries
end
end ActionAudit

/-! Duality, simple local factors, and the ordered-pair criterion. -/

#check ThreePlane.Duality.duality_transfer
#check ThreePlane.Duality.dual_degree
#check ThreePlane.Duality.dual_positive
#check ThreePlane.Duality.dual_actions_with_inertia
#check ThreePlane.Moving.fiber_duality_all
#check ThreePlane.Place.nonreduced_divisor_iff_all
#check ThreePlane.Place.inertia_pairs
#check ThreePlane.Place.inertia_at_nonreduced
#check ThreePlane.Place.alternating_iff_even
#check ThreePlane.Pair.loss_bound_of_twice
#check ThreePlane.Place.schubert_symmetric_min
#check ThreePlane.Place.schubert_symmetric_of_twice
#check ThreePlane.Place.symmetric_iff_loss_bound
#print axioms ThreePlane.Duality.duality_transfer
#print axioms ThreePlane.Duality.dual_actions_with_inertia
#print axioms ThreePlane.Place.schubert_symmetric_min
#print axioms ThreePlane.Place.nonreduced_divisor_iff_all
#print axioms ThreePlane.Place.inertia_pairs
#print axioms ThreePlane.Place.alternating_iff_even
#print axioms ThreePlane.Pair.loss_bound_of_twice
#print axioms ThreePlane.Place.schubert_symmetric_of_twice
#print axioms ThreePlane.Place.symmetric_iff_loss_bound

namespace FiberAudit


open Module ThreePlane ThreePlane.Affine ThreePlane.Frame ThreePlane.Bridge
open ThreePlane.Moving ThreePlane.Duality
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

#print axioms ThreePlane.Moving.divisorial_fiber
#print axioms ThreePlane.Moving.no_second_lift_big
#print axioms ThreePlane.Moving.exists_arc
#print axioms ThreePlane.Duality.finite_stalk_all
#check @ThreePlane.Moving.divisorial_fiber

theorem arcAudit {K L ι : Type} [Field K] [CharZero K] [Field L] [Algebra K L]
    [IsAlgClosed L] [Fintype ι] {n k m : ℕ} {a : ι → Fin k → ℕ}
    {x : ↥(strictIndices ι n) → L}
    (size : n = k + m) (rows : ∀ i, Antitone (a i)) (bound : ∀ i j, a i j ≤ m)
    (area : ∑ i, ∑ j, a i j = k * m)
    (positive : ∃ H : Submodule (AlgebraicClosure (CellField K ι n))
          (Fin n → AlgebraicClosure (CellField K ι n)),
      finrank (AlgebraicClosure (CellField K ι n)) H = k ∧ ∀ i (j : Fin k), j.val + 1 ≤
        finrank (AlgebraicClosure (CellField K ι n)) ↥(H ⊓ flag (geometricCell K ι n i)
          (m + (j.val+1) - a i j)))
    (ht : (aeval (R := K) x).ker.height = 1) :
    let G := ↥(solutions (geometricCell K ι n) a m)
    let T := {H : Submodule L (Fin n → L) // finrank L H = k ∧ ∀ i (j : Fin k),
      j.val + 1 ≤ finrank L ↥(H ⊓ flag (cellFrame (cellOver L x) i) (m + (j.val+1) - a i j))}
    let d := Nat.card G
    let r := Nat.card T
    let A := (Fin (d - r) → DualNumber L) × (Fin (2*r-d) → L)
    let f := projection (universalRows K n a m) m
    let y := Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom)
    Finite G ∧ Finite T ∧ 0 < r ∧ r ≤ d ∧ d ≤ 2*r ∧
      ∃ e : pullback f y ≅ Spec ↧A,
        e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap L A)) = pullback.snd f y := by
  have shape : Shape a n m := ⟨size,rows,bound,area⟩
  have pos : ∃ H, Solution (geometricCell K ι n) a m H := positive
  have fg := (geometric_cell_finite K shape).1
  have fs := finite_special_all shape pos ht
  have hp : 0 < genericDegree K n m a := Nat.card_pos_iff.mpr
    ⟨⟨⟨pos.choose, pos.choose_spec⟩⟩, fg⟩
  obtain ⟨hr,hd,iso⟩ := divisorial_fiber shape pos ht
  have hs : 0 < Nat.card ↥(solutions (cellFrame (cellOver L x)) a m) := by omega
  exact ⟨fg,fs,hs,hr,hd,iso⟩

#print axioms arcAudit

open ThreePlane.Trait ThreePlane.Place

theorem arcAuditAtPrime {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    {n k m : ℕ} {a : ι → Fin k → ℕ}
    (s : Shape a n m)
    (positive : ∃ H, Solution (geometricCell K ι n) a m H)
    (b : Spec ↧(CellRing K ι n)) (ht : b.asIdeal.height = 1)
    (L : Type) [Field L] [IsAlgClosed L] [Algebra (Ring b) L]
    [IsLocalHom (algebraMap (Ring b) L)] :
    let f := schubertMap K n m a
    let yg := Spec.map (CommRingCat.ofHom
      (algebraMap (CellRing K ι n) (AlgebraicClosure (CellField K ι n))))
    let ys := point b L
    let G := {w : Spec ↧(AlgebraicClosure (CellField K ι n)) ⟶ SchubertIncidence K n m a //
        w ≫ f = yg}
    let T := {w : Spec ↧L ⟶ SchubertIncidence K n m a // w ≫ f = ys}
    let d := Nat.card G
    let r := Nat.card T
    let A := (Fin (d - r) → DualNumber L) × (Fin (2*r-d) → L)
    Finite G ∧ Finite T ∧ 0 < r ∧ r ≤ d ∧ d ≤ 2*r ∧
      ∃ e : pullback f ys ≅ Spec ↧A,
        e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap L A)) = pullback.snd f ys := by
  obtain ⟨_, x, hx, hy⟩ := residue_coordinates b ht L
  let y := Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom)
  have spec := specRows (aeval (R := K) x).toRingHom (rowSpans_aeval x a m)
  rw [← hy] at spec
  have eg := fieldLifts (generic_rows K n m a) s.size
  have es := fieldLifts spec s.size
  have fg := (geometric_cell_finite K s).1
  have fs := finite_special_all s positive hx
  have hp : 0 < genericDegree K n m a := Nat.card_pos_iff.mpr
    ⟨⟨⟨positive.choose, positive.choose_spec⟩⟩, fg⟩
  obtain ⟨hr,hd,iso⟩ := divisorial_fiber s positive hx
  have hs : 0 < Nat.card ↥(solutions (cellFrame (cellOver L x)) a m) := by omega
  refine ⟨eg.finite_iff.mpr fg,es.finite_iff.mpr fs,?_⟩
  rw [Nat.card_congr eg, Nat.card_congr es, hy]
  exact ⟨hs,hr,hd,iso⟩

#print axioms arcAuditAtPrime
end FiberAudit

open Module ThreePlane.Frame ThreePlane.Place ThreePlane.Bridge
open AlgebraicGeometry CategoryTheory MvPolynomial

namespace OrderedAudit

variable {K ι : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι]
  {k n m : ℕ} {a : ι → Fin k → ℕ}
  (hn : n = k + m) (hr : ∀ i, Antitone (a i)) (hb : ∀ i j, a i j ≤ m)
  (ha : ∑ i, ∑ j, a i j = k * m)

local notation "F₀" => FractionRing (CellRing K ι n)
local notation "Ω₀" => AlgebraicClosure F₀
local notation "G₀" => (Ω₀ ≃ₐ[F₀] Ω₀)
abbrev Planes (K ι : Type) [Field K] (n m : ℕ) (a : ι → Fin k → ℕ) :=
  { H : Submodule (AlgebraicClosure (CellField K ι n)) (Fin n → AlgebraicClosure (CellField K ι n)) //
  finrank (AlgebraicClosure (CellField K ι n)) H = k ∧
    ∀ (i : ι) (j : Fin k), j.val + 1 ≤ finrank (AlgebraicClosure (CellField K ι n))
      ↥(H ⊓ flag (geometricCell K ι n i) (m + (j.val + 1) - a i j)) }
local notation "P₀" => Planes K ι n m a
local notation "I₀" => GeoPoints (schubertMap K n m a) Ω₀

variable (positive : Nonempty (Planes K ι n m a))

include hn hr hb ha positive

/-- Either ordered-pair condition suffices for both full permutation conclusions. -/
theorem ordered
    (pairs :
      (∀ u v x y : P₀, u ≠ v → x ≠ y → ∃ σ : G₀,
        conjugatePlane σ u.val = x.val ∧ conjugatePlane σ v.val = y.val) ∨
      (∀ u v x y : I₀, u ≠ v → x ≠ y → ∃ σ : G₀,
        Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ u.val = x.val ∧
        Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ v.val = y.val)) :
    (∀ τ : P₀ ≃ P₀, ∃ σ : G₀, ∀ H : P₀, conjugatePlane σ H.val = (τ H).val) ∧
    (∀ τ : I₀ ≃ I₀, ∃ σ : G₀, ∀ H : I₀,
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ H.val = (τ H).val) := by
  have s : Shape a n m := ⟨hn, hr, hb, ha⟩
  obtain ⟨H⟩ := positive
  have p : ∃ Q, Solution (geometricCell K ι n) a m Q := ⟨H.val, H.property⟩
  have h := schubert_symmetric_of_twice s p (by
    rcases pairs with h | h
    · intro u v x y huv hxy
      obtain ⟨σ, f, g⟩ := h u v x y huv hxy
      exact ⟨σ, Subtype.ext f, Subtype.ext g⟩
    · apply ThreePlane.Cover.Twice.transfer
        (fieldLifts (generic_rows K n m a) hn) (incidence_equivariant K a hn)
      intro u v x y huv hxy
      obtain ⟨σ, f, g⟩ := h u v x y huv hxy
      exact ⟨σ, Subtype.ext f, Subtype.ext g⟩)
  constructor
  · intro τ
    obtain ⟨σ, hσ⟩ := h.1 τ
    exact ⟨σ, fun X => congrArg Subtype.val (DFunLike.congr_fun hσ X)⟩
  · intro τ
    obtain ⟨σ, hσ⟩ := h.2 τ
    exact ⟨σ, fun X => congrArg Subtype.val (DFunLike.congr_fun hσ X)⟩

theorem loss :
    ((∀ τ : P₀ ≃ P₀, ∃ σ : G₀, ∀ H : P₀, conjugatePlane σ H.val = (τ H).val) ∧
     (∀ τ : I₀ ≃ I₀, ∃ σ : G₀, ∀ H : I₀,
       Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ H.val = (τ H).val)) ↔
     ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L]
       (x : ↥(strictIndices ι n) → L), (aeval (R := K) x).ker.height = 1 →
       Nat.card P₀ ≤ Nat.card ↥(solutions (cellFrame (cellOver L x)) a m) + 1 := by
  obtain ⟨H⟩ := positive
  have s : Shape a n m := ⟨hn, hr, hb, ha⟩
  have p : ∃ Q, Solution (geometricCell K ι n) a m Q := ⟨H.val, H.property⟩
  refine Iff.trans ?_ (symmetric_iff_loss_bound s p)
  constructor
  · rintro ⟨h, h'⟩
    constructor
    · intro τ
      obtain ⟨σ, hσ⟩ := h τ
      exact ⟨σ, Equiv.Perm.ext fun X => Subtype.ext (hσ X)⟩
    · intro τ
      obtain ⟨σ, hσ⟩ := h' τ
      exact ⟨σ, Equiv.Perm.ext fun X => Subtype.ext (hσ X)⟩
  · rintro ⟨h, h'⟩
    constructor
    · intro τ
      obtain ⟨σ, hσ⟩ := h τ
      exact ⟨σ, fun X => congrArg Subtype.val (DFunLike.congr_fun hσ X)⟩
    · intro τ
      obtain ⟨σ, hσ⟩ := h' τ
      exact ⟨σ, fun X => congrArg Subtype.val (DFunLike.congr_fun hσ X)⟩

#print axioms ordered
#print axioms loss
#print axioms ThreePlane.Place.incidence_symmetric_iff_twice
#print axioms ThreePlane.Place.symmetric_iff_twice

end OrderedAudit

namespace ProfileAudit

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Pair Module

#check orbit_iff_center
#check profile_gap
#check difference_bound
#check orbit_count
#check rank_bound
#check swap_pair
#check invariant_matrices_commute
#check centers_iff
#check top_mem_centers_iff
#check bounded_iff
#check mem_centerValues
#check classify_schubert
#check schubert_symmetric_min_arithmetic
#print ThreePlane.Profile.Pass
#print ThreePlane.Profile.integralTemplate
#print ThreePlane.Profile.sweepMatrix
#print ThreePlane.Profile.Allowed
#print ThreePlane.Profile.jacobianMinor

variable {K ι : Type} [Field K] [CharZero K] [Fintype ι] {k n m : ℕ}
    {a : ι → Fin k → ℕ}

theorem pair (s : Shape a n m)
    (A B C D : ↥(solutions (geometricCell K ι n) a m)) :
    (∃ σ : Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n,
      geometricAction K n m a σ A = C ∧ geometricAction K n m a σ B = D) ↔
      finrank (Generic K ι n) ↥(A.val ⊓ B.val) = finrank (Generic K ι n) ↥(C.val ⊓ D.val) :=
  orbit_iff_center s A B C D

open scoped Classical in
/-- This set is specified without any field or geometric parameters. -/
def fromMinors (s : Shape a n m) : Set ℕ :=
  {t | ∃ d : ArmVertex ι n → Fin (n+1), (d none).val = t ∧
    Feasible (heights s) k (fun v => (d v).val) ∧
    ∃ c : Entry ι n → Vars ι n,
      (Matrix.of fun i j : Entry ι n => MvPolynomial.pderiv (c j)
        (integralTemplate (heights s) k (fun v => (d v).val) i)).det ≠ 0}

theorem fromMinors_eq (s : Shape a n m) : fromMinors s = centers s := by
  ext t
  rw [bounded_iff]
  exact exists_congr (fun _ => and_comm)

theorem test (K : Type) [Field K] [CharZero K] (s : Shape a n m) :
    (k ∈ fromMinors s ↔ ∃ H, Solution (geometricCell K ι n) a m H) ∧
    (fromMinors s).ncard ≤ min k m / 2 + 1 ∧
    (k ∈ fromMinors s →
      (Function.Surjective (geometricAction K n m a) ↔ (fromMinors s).ncard ≤ 2) ∧
      (Function.Surjective (incidenceAction K n m a) ↔ (fromMinors s).ncard ≤ 2)) := by
  rw [fromMinors_eq]
  exact ⟨top_mem_centers_iff K s,rank_bound s,fun h =>
    classify_schubert s ((top_mem_centers_iff K s).mp h)⟩

#print axioms pair
#print axioms test
#print axioms ThreePlane.Profile.invariant_matrices_commute
#print axioms ThreePlane.Place.schubert_symmetric_min_arithmetic

end ProfileAudit

namespace BlockAudit

open ThreePlane.Blocks ThreePlane.Frame ThreePlane.Profile Module

#check rank_bound_three
#check centers_single
#check schubert_symmetric_three_flags
#check rational_test
#check blockOrder
#check primitive_iff
#print ThreePlane.Blocks.inputs
#print ThreePlane.Blocks.relations
#print ThreePlane.Blocks.system
#print ThreePlane.Blocks.sumEqs
#print ThreePlane.Blocks.Admissible

variable {K ι : Type} [Field K] [CharZero K] [Fintype ι] {k n m : ℕ}
    {a : ι → Fin k → ℕ}

/-- Compare the rational ideal with the actual common-plane dimensions
for any finite number of labeled geometric solutions. -/
theorem pattern_test (K : Type) [Field K] [CharZero K] (s : Shape a n m)
    {I : Type} [Finite I] (D : I → I → ℕ) :
    Ideal.span (relations ℚ n m a D) ≠ ⊤ ↔
      ∃ p : I → ↥(solutions (geometricCell K ι n) a m),
        ∀ i j, finrank (Generic K ι n) ↥((p i).val ⊓ (p j).val) = D i j := by
  rw [← show Occurs ℚ n m a D = (Ideal.span (relations ℚ n m a D) ≠ ⊤) from rfl,
    rational_test K s]
  exact exists_congr fun _ => ⟨fun h i j => congrFun (congrFun h i) j,
    fun h => funext fun i => funext fun j => h i j⟩

theorem partition_test (s : Shape a n m)
    (p : ∃ P, Solution (geometricCell K ι n) a m P) :
    (∀ B : Setoid ↥(solutions (geometricCell K ι n) a m),
      (∀ σ P Q, B.r P Q →
        B.r (geometricAction K n m a σ P) (geometricAction K n m a σ Q)) →
      (∀ P Q, B.r P Q → P = Q) ∨ (∀ P Q, B.r P Q)) ↔
    ∀ T, Admissible s T → T = {k} ∨ T = centers s :=
  primitive_iff s p

#print axioms pattern_test
#print axioms partition_test
#print axioms ThreePlane.Blocks.blockOrder
#print axioms ThreePlane.Place.schubert_symmetric_three_flags

end BlockAudit

#check ThreePlane.Blocks.outside
#check ThreePlane.Blocks.rank_of_incomparable
#check ThreePlane.Blocks.invariant_chain
#check ThreePlane.Blocks.small_chain
#check ThreePlane.Tables.rational_test
#check ThreePlane.Tables.enumeration_iff
#check ThreePlane.Tables.necessary
#check ThreePlane.Tables.preserves_blocks
#print axioms ThreePlane.Blocks.small_chain
#print axioms ThreePlane.Tables.rational_test
#print axioms ThreePlane.Tables.enumeration_iff
#print axioms ThreePlane.Tables.necessary
#print axioms ThreePlane.Tables.preserves_blocks

#check ThreePlane.Profile.Motion.regular_of_independent
#check ThreePlane.Profile.Motion.independent_of_regular
#check ThreePlane.Profile.Motion.combine
#check ThreePlane.Profile.Motion.disjoint_free
#check ThreePlane.Profile.feasible_zero_iff
#check ThreePlane.Profile.feasible_of_disjoint
#check ThreePlane.Profile.disjoint_iff_staircase
#check ThreePlane.Profile.Tile.nonempty_of_packing
#check ThreePlane.Profile.cutting_bound
#check ThreePlane.Profile.Gr510.positive
#check ThreePlane.Profile.Gr510.disjoint_pair
#check ThreePlane.Profile.Gr510.no_cut
#print axioms ThreePlane.Profile.disjoint_iff_staircase
#print axioms ThreePlane.Profile.Tile.nonempty_of_packing
#print axioms ThreePlane.Profile.Gr510.no_cut

#check ThreePlane.Profile.mixed_trim
#check ThreePlane.Profile.staircase_cost
#check ThreePlane.Profile.ignored_estimate
#check ThreePlane.Profile.far_unique
#check ThreePlane.Profile.far_gap_three
#check ThreePlane.Profile.twice_staircase
#check ThreePlane.Place.schubert_symmetric_staircase
#print axioms ThreePlane.Profile.ignored_estimate
#print axioms ThreePlane.Profile.far_gap_three
#print axioms ThreePlane.Place.schubert_symmetric_staircase

/- Balanced packets, the canonical change and the primitive theorem. -/
#check ThreePlane.Exchange.pair_zero
#check ThreePlane.Exchange.change_exists
#check ThreePlane.Exchange.Change.unique
#check ThreePlane.Exchange.Change.balanced
#check ThreePlane.Exchange.exchange_table
#check ThreePlane.Exchange.shift_bound
#check ThreePlane.Exchange.Problem.reduce
#check ThreePlane.Exchange.Reduction.dichotomy
#check ThreePlane.Exchange.Problem.pair_center
#check ThreePlane.Exchange.PacketBridge.same
#check ThreePlane.Exchange.split_unique
#check ThreePlane.Exchange.independent_action
#check ThreePlane.Exchange.supported_cuts
#check ThreePlane.Exchange.Orbital.rectangular
#check ThreePlane.Exchange.Rectangular.exchange_out
#check ThreePlane.Exchange.Rectangular.exchange_in
#check ThreePlane.Exchange.Letters.Labels.classify_noncomplete
#check ThreePlane.Exchange.Letters.Labels.classify_connected
#check ThreePlane.Exchange.Problem.primitive_model
#check ThreePlane.Exchange.SameAction
#check ThreePlane.Exchange.SubsetModel
#check ThreePlane.Place.schubert_primitive
#check ThreePlane.Place.schubert_primitive_iff
#check ThreePlane.Place.primitive_parameters
#print axioms ThreePlane.Exchange.pair_zero
#print axioms ThreePlane.Exchange.change_exists
#print axioms ThreePlane.Exchange.Change.unique
#print axioms ThreePlane.Exchange.Change.balanced
#print axioms ThreePlane.Exchange.exchange_table
#print axioms ThreePlane.Exchange.shift_bound
#print axioms ThreePlane.Exchange.Problem.reduce
#print axioms ThreePlane.Exchange.Reduction.dichotomy
#print axioms ThreePlane.Exchange.Problem.pair_center
#print axioms ThreePlane.Exchange.PacketBridge.same
#print axioms ThreePlane.Exchange.split_unique
#print axioms ThreePlane.Exchange.independent_action
#print axioms ThreePlane.Exchange.supported_cuts
#print axioms ThreePlane.Exchange.Orbital.rectangular
#print axioms ThreePlane.Exchange.Rectangular.exchange_out
#print axioms ThreePlane.Exchange.Rectangular.exchange_in
#print axioms ThreePlane.Exchange.Letters.Labels.classify_noncomplete
#print axioms ThreePlane.Exchange.Letters.Labels.classify_connected
#print axioms ThreePlane.Exchange.Problem.primitive_model
#print axioms ThreePlane.Place.schubert_primitive
#print axioms ThreePlane.Place.schubert_primitive_iff
#print axioms ThreePlane.Place.primitive_parameters

#check ThreePlane.Exchange.Problem.component
#check ThreePlane.Exchange.Problem.complete_drop
#check ThreePlane.Exchange.Problem.noncomplete_drop
#check ThreePlane.Exchange.Problem.decrease
#check ThreePlane.Exchange.Problem.noncomplete_full
#check ThreePlane.Exchange.Problem.full_of_isolated
#check ThreePlane.Exchange.Problem.recursive_of_signed
#check ThreePlane.Exchange.Problem.full_iff_chain
#check ThreePlane.Exchange.Problem.obstruction
#check ThreePlane.Place.schubert_obstruction
#check ThreePlane.Exchange.Wreath.full_iff
#check ThreePlane.Exchange.Wreath.Signed.exact
#check ThreePlane.Exchange.Wreath.recursive_lift
#check ThreePlane.Exchange.Wreath.full_reorder
#check ThreePlane.Exchange.Four.realize
#check ThreePlane.Exchange.Four.family
#check ThreePlane.Exchange.Four.primitive_iff
#check ThreePlane.Exchange.Four.primitive_realization
#check ThreePlane.Exchange.Problem.arrow_generation
#check ThreePlane.Exchange.Problem.inertia_square
#check ThreePlane.Exchange.Problem.exists_inertia_involution
#print axioms ThreePlane.Exchange.Problem.component
#print axioms ThreePlane.Exchange.Problem.complete_drop
#print axioms ThreePlane.Exchange.Problem.noncomplete_drop
#print axioms ThreePlane.Exchange.Problem.decrease
#print axioms ThreePlane.Exchange.Problem.noncomplete_full
#print axioms ThreePlane.Exchange.Problem.full_of_isolated
#print axioms ThreePlane.Exchange.Problem.recursive_of_signed
#print axioms ThreePlane.Exchange.Problem.full_iff_chain
#print axioms ThreePlane.Exchange.Problem.obstruction
#print axioms ThreePlane.Place.schubert_obstruction
#print axioms ThreePlane.Exchange.Wreath.full_iff
#print axioms ThreePlane.Exchange.Wreath.Signed.exact
#print axioms ThreePlane.Exchange.Wreath.recursive_lift
#print axioms ThreePlane.Exchange.Wreath.full_reorder
#print axioms ThreePlane.Exchange.Four.realize
#print axioms ThreePlane.Exchange.Four.family
#print axioms ThreePlane.Exchange.Four.primitive_iff
#print axioms ThreePlane.Exchange.Four.primitive_realization
#print axioms ThreePlane.Exchange.Problem.arrow_generation
#print axioms ThreePlane.Exchange.Problem.inertia_square
#print axioms ThreePlane.Exchange.Problem.exists_inertia_involution

#check ThreePlane.Exchange.Problem.inertia_shift
#check ThreePlane.Exchange.Problem.inertia_signed
#check ThreePlane.Exchange.Problem.inertia_pair_orbit
#check ThreePlane.Exchange.Problem.balanced_symmetric
#check ThreePlane.Exchange.Problem.balanced_primitive
#check ThreePlane.Exchange.Problem.nontrivial_quotient
#check ThreePlane.Exchange.Problem.clique_representative
#check ThreePlane.Exchange.CliqueMap.signed_of_inertia
#check ThreePlane.Exchange.Obstruction.horizontal
#check ThreePlane.Place.schubert_middle
#check ThreePlane.Place.schubert_uncut
#check ThreePlane.Place.schubert_recursive_iff_full
#check ThreePlane.Place.schubert_horizontal
#check ThreePlane.Exchange.Branch.Duo.flat_or_rev
#check ThreePlane.Exchange.Branch.Duo.coherent
#check ThreePlane.Exchange.Branch.Core.residual
#check ThreePlane.Exchange.Branch.Core.nonzero_all
#check ThreePlane.Exchange.Wreath.Signed.color_stage
#check ThreePlane.Exchange.Obstruction.star_obstruction
#check ThreePlane.Exchange.Obstruction.disjoint_impossible
#check ThreePlane.Exchange.Obstruction.rigid_general_constant
#check ThreePlane.Exchange.Realize.Regular.decompose
#check ThreePlane.Exchange.Realize.FourExtension.realize
#check ThreePlane.Exchange.Realize.radical_read
#check ThreePlane.Exchange.Realize.independent_of_pullbacks
#check ThreePlane.Exchange.Realize.independent_square_classes
#print axioms ThreePlane.Exchange.Problem.inertia_shift
#print axioms ThreePlane.Exchange.Problem.inertia_signed
#print axioms ThreePlane.Exchange.Problem.inertia_pair_orbit
#print axioms ThreePlane.Exchange.Problem.balanced_symmetric
#print axioms ThreePlane.Exchange.Problem.balanced_primitive
#print axioms ThreePlane.Exchange.Problem.nontrivial_quotient
#print axioms ThreePlane.Exchange.Problem.clique_representative
#print axioms ThreePlane.Exchange.CliqueMap.signed_of_inertia
#print axioms ThreePlane.Exchange.Obstruction.horizontal
#print axioms ThreePlane.Place.schubert_middle
#print axioms ThreePlane.Place.schubert_uncut
#print axioms ThreePlane.Place.schubert_recursive_iff_full
#print axioms ThreePlane.Place.schubert_horizontal
#print axioms ThreePlane.Exchange.Branch.Duo.flat_or_rev
#print axioms ThreePlane.Exchange.Branch.Duo.coherent
#print axioms ThreePlane.Exchange.Branch.Core.residual
#print axioms ThreePlane.Exchange.Branch.Core.nonzero_all
#print axioms ThreePlane.Exchange.Wreath.Signed.color_stage
#print axioms ThreePlane.Exchange.Obstruction.star_obstruction
#print axioms ThreePlane.Exchange.Obstruction.disjoint_impossible
#print axioms ThreePlane.Exchange.Obstruction.rigid_general_constant
#print axioms ThreePlane.Exchange.Realize.Regular.decompose
#print axioms ThreePlane.Exchange.Realize.FourExtension.realize
#print axioms ThreePlane.Exchange.Realize.radical_read
#print axioms ThreePlane.Exchange.Realize.independent_of_pullbacks
#print axioms ThreePlane.Exchange.Realize.independent_square_classes

#check ThreePlane.Place.schubert_recursive
#check ThreePlane.Place.schubert_full_iff
#check ThreePlane.Place.schubert_full_small
#check ThreePlane.Exchange.Problem.recursive
#check ThreePlane.Exchange.vertical_exists
#check ThreePlane.Exchange.VerticalExists.in_clique
#check ThreePlane.Exchange.Problem.complete_drop_euler
#check ThreePlane.Exchange.PacketChart.split_exists
#check ThreePlane.Exchange.PacketChart.exposed
#check ThreePlane.Exchange.PacketChart.exposed_inertia
#check ThreePlane.Exchange.PacketChart.horizontal_label
#check ThreePlane.Exchange.PacketChart.vertical_inertia
#check ThreePlane.Exchange.PacketChart.lift_label_inertia
#check ThreePlane.Exchange.Block.Chart.inertia_perp
#check ThreePlane.Exchange.Residual.At.projections
#check ThreePlane.Exchange.Residual.common_projection
#check ThreePlane.Exchange.Residual.amalgamate
#check ThreePlane.Exchange.Residual.refine_center
#check ThreePlane.Exchange.Residual.Collision.projection
#check ThreePlane.Exchange.Residual.rational_projection
#check ThreePlane.Exchange.Residual.selected_label
#check ThreePlane.Exchange.Residual.proper_horizontal
#check ThreePlane.Exchange.Residual.LinearMotions.rational
#check ThreePlane.Exchange.Obstruction.RankTest.mutual_impossible
#check ThreePlane.Exchange.Realize.four_independent
#print axioms ThreePlane.Place.schubert_recursive
#print axioms ThreePlane.Place.schubert_full_iff
#print axioms ThreePlane.Place.schubert_full_small
#print axioms ThreePlane.Exchange.Problem.recursive
#print axioms ThreePlane.Exchange.vertical_exists
#print axioms ThreePlane.Exchange.VerticalExists.in_clique
#print axioms ThreePlane.Exchange.Problem.complete_drop_euler
#print axioms ThreePlane.Exchange.PacketChart.split_exists
#print axioms ThreePlane.Exchange.PacketChart.exposed
#print axioms ThreePlane.Exchange.PacketChart.exposed_inertia
#print axioms ThreePlane.Exchange.PacketChart.horizontal_label
#print axioms ThreePlane.Exchange.PacketChart.vertical_inertia
#print axioms ThreePlane.Exchange.PacketChart.lift_label_inertia
#print axioms ThreePlane.Exchange.Block.Chart.inertia_perp
#print axioms ThreePlane.Exchange.Residual.At.projections
#print axioms ThreePlane.Exchange.Residual.common_projection
#print axioms ThreePlane.Exchange.Residual.amalgamate
#print axioms ThreePlane.Exchange.Residual.refine_center
#print axioms ThreePlane.Exchange.Residual.Collision.projection
#print axioms ThreePlane.Exchange.Residual.rational_projection
#print axioms ThreePlane.Exchange.Residual.selected_label
#print axioms ThreePlane.Exchange.Residual.proper_horizontal
#print axioms ThreePlane.Exchange.Residual.LinearMotions.rational
#print axioms ThreePlane.Exchange.Obstruction.RankTest.mutual_impossible
#print axioms ThreePlane.Exchange.Realize.four_independent

#check ThreePlane.Place.schubert_full_of_rank
#check ThreePlane.Exchange.Problem.mixed_flat
#check ThreePlane.Exchange.Problem.generatorData
#check ThreePlane.Exchange.Problem.complete_generators
#check ThreePlane.Exchange.PacketChart.orientation
#check ThreePlane.Exchange.PacketChart.pair_regular
#check ThreePlane.Exchange.CutRegular.descend
#check ThreePlane.Exchange.Branch.Duo.tangent_rank
#check ThreePlane.Exchange.Branch.Duo.rank_divisor
#check ThreePlane.Exchange.Branch.Duo.rank_incidence
#check ThreePlane.Exchange.Branch.RankDivisor.ideal_eq
#check ThreePlane.Exchange.Obstruction.Position.choose
#check ThreePlane.Exchange.Obstruction.incompatible
#check ThreePlane.Exchange.Obstruction.ImageTest.mutual_impossible
#check ThreePlane.Exchange.Obstruction.SideTest.mutual_impossible
#check ThreePlane.Exchange.RankIncidence.toData
#check ThreePlane.Exchange.Problem.present
#check ThreePlane.Exchange.CliqueMap.full_of_rank
#check ThreePlane.Exchange.Problem.full_of_rank
#check ThreePlane.Exchange.Realize.four_extension
#check ThreePlane.Exchange.Realize.realize
#check ThreePlane.Exchange.Realize.realize_both
#check ThreePlane.Exchange.CutRegular.chart_irreducible
#check ThreePlane.Exchange.CutField.irreducible
#check ThreePlane.Exchange.Branch.Duo.rank_gradient
#check ThreePlane.Exchange.PacketChart.gradient_vanish
#check ThreePlane.Exchange.PacketChart.gradient_test
#check ThreePlane.Exchange.CutField.absolute
#check ThreePlane.Exchange.CutField.absolute_mixed
#check ThreePlane.Exchange.CutField.relative_ideal
#check ThreePlane.Exchange.PacketChart.mixed_matches
#check ThreePlane.Exchange.Branch.Duo.absolute_side
#check ThreePlane.Exchange.CutField.projective
#check ThreePlane.Exchange.CutField.separate_chain
#check ThreePlane.Exchange.CutField.universal_cross
#check ThreePlane.Exchange.CutField.transfer_prime
#check ThreePlane.Exchange.PacketChart.DivisorAt.marked_data
#check ThreePlane.Exchange.PacketChart.DivisorAt.marked_height
#check ThreePlane.Exchange.PacketChart.exterior_euler_of_flat
#check ThreePlane.Exchange.Block.Chart.velocity_inside
#check ThreePlane.Exchange.Block.Chart.velocity_outside
#check ThreePlane.Exchange.PacketChart.DivisorAt.projective_inside
#check ThreePlane.Exchange.PacketChart.DivisorAt.projective_outside
#check ThreePlane.Exchange.PacketChart.cut_inside
#check ThreePlane.Exchange.PacketChart.cut_outside
#check ThreePlane.Exchange.CutField.transfer_regular
#check ThreePlane.Exchange.CutRegular.regular_over
#check ThreePlane.Exchange.PacketChart.separate_crossing
#check ThreePlane.Exchange.PacketChart.marked_pair
#check ThreePlane.Exchange.Block.Chart.agree_fill
#check ThreePlane.Exchange.Block.Chart.Agrees.perturb
#check ThreePlane.Exchange.Block.Chart.perturb_all
#print axioms ThreePlane.Place.schubert_full_of_rank
#print axioms ThreePlane.Exchange.Problem.mixed_flat
#print axioms ThreePlane.Exchange.Problem.generatorData
#print axioms ThreePlane.Exchange.Problem.complete_generators
#print axioms ThreePlane.Exchange.PacketChart.orientation
#print axioms ThreePlane.Exchange.PacketChart.pair_regular
#print axioms ThreePlane.Exchange.CutRegular.descend
#print axioms ThreePlane.Exchange.Branch.Duo.tangent_rank
#print axioms ThreePlane.Exchange.Branch.Duo.rank_divisor
#print axioms ThreePlane.Exchange.Branch.Duo.rank_incidence
#print axioms ThreePlane.Exchange.Branch.RankDivisor.ideal_eq
#print axioms ThreePlane.Exchange.Obstruction.Position.choose
#print axioms ThreePlane.Exchange.Obstruction.incompatible
#print axioms ThreePlane.Exchange.Obstruction.ImageTest.mutual_impossible
#print axioms ThreePlane.Exchange.Obstruction.SideTest.mutual_impossible
#print axioms ThreePlane.Exchange.RankIncidence.toData
#print axioms ThreePlane.Exchange.Problem.present
#print axioms ThreePlane.Exchange.CliqueMap.full_of_rank
#print axioms ThreePlane.Exchange.Problem.full_of_rank
#print axioms ThreePlane.Exchange.Realize.four_extension
#print axioms ThreePlane.Exchange.Realize.realize
#print axioms ThreePlane.Exchange.Realize.realize_both
#print axioms ThreePlane.Exchange.CutRegular.chart_irreducible
#print axioms ThreePlane.Exchange.CutField.irreducible
#print axioms ThreePlane.Exchange.Branch.Duo.rank_gradient
#print axioms ThreePlane.Exchange.PacketChart.gradient_vanish
#print axioms ThreePlane.Exchange.PacketChart.gradient_test
#print axioms ThreePlane.Exchange.CutField.absolute
#print axioms ThreePlane.Exchange.CutField.absolute_mixed
#print axioms ThreePlane.Exchange.CutField.relative_ideal
#print axioms ThreePlane.Exchange.PacketChart.mixed_matches
#print axioms ThreePlane.Exchange.Branch.Duo.absolute_side
#print axioms ThreePlane.Exchange.CutField.projective
#print axioms ThreePlane.Exchange.CutField.separate_chain
#print axioms ThreePlane.Exchange.CutField.universal_cross
#print axioms ThreePlane.Exchange.CutField.transfer_prime
#print axioms ThreePlane.Exchange.PacketChart.DivisorAt.marked_data
#print axioms ThreePlane.Exchange.PacketChart.DivisorAt.marked_height
#print axioms ThreePlane.Exchange.PacketChart.exterior_euler_of_flat
#print axioms ThreePlane.Exchange.Block.Chart.velocity_inside
#print axioms ThreePlane.Exchange.Block.Chart.velocity_outside
#print axioms ThreePlane.Exchange.PacketChart.DivisorAt.projective_inside
#print axioms ThreePlane.Exchange.PacketChart.DivisorAt.projective_outside
#print axioms ThreePlane.Exchange.PacketChart.cut_inside
#print axioms ThreePlane.Exchange.PacketChart.cut_outside
#print axioms ThreePlane.Exchange.CutField.transfer_regular
#print axioms ThreePlane.Exchange.CutRegular.regular_over
#print axioms ThreePlane.Exchange.PacketChart.separate_crossing
#print axioms ThreePlane.Exchange.PacketChart.marked_pair
#print axioms ThreePlane.Exchange.Block.Chart.agree_fill
#print axioms ThreePlane.Exchange.Block.Chart.Agrees.perturb
#print axioms ThreePlane.Exchange.Block.Chart.perturb_all
#check ThreePlane.Exchange.Branch.FrameLaw.char_scale
#print axioms ThreePlane.Exchange.Branch.FrameLaw.char_scale
#check ThreePlane.Exchange.Branch.FrameLaw.Stable.over_constants
#print axioms ThreePlane.Exchange.Branch.FrameLaw.Stable.over_constants
#check ThreePlane.Exchange.Branch.FrameLaw.Stable.covariance
#print axioms ThreePlane.Exchange.Branch.FrameLaw.Stable.covariance
#check ThreePlane.Exchange.Branch.RankDivisor.covariance
#print axioms ThreePlane.Exchange.Branch.RankDivisor.covariance
#check ThreePlane.Exchange.Obstruction.Covariant.associated
#print axioms ThreePlane.Exchange.Obstruction.Covariant.associated
#check ThreePlane.Exchange.Obstruction.Covariant.semi
#print axioms ThreePlane.Exchange.Obstruction.Covariant.semi
#check ThreePlane.Exchange.Obstruction.Covariant.split
#print axioms ThreePlane.Exchange.Obstruction.Covariant.split
#check ThreePlane.Exchange.Obstruction.Covariant.weight_zero_of_extension
#print axioms ThreePlane.Exchange.Obstruction.Covariant.weight_zero_of_extension
#check ThreePlane.Exchange.Obstruction.MixedAt.gradient
#print axioms ThreePlane.Exchange.Obstruction.MixedAt.gradient
#check ThreePlane.Exchange.Obstruction.MixedAt.observation
#print axioms ThreePlane.Exchange.Obstruction.MixedAt.observation
#check ThreePlane.Exchange.Obstruction.kernel_test
#print axioms ThreePlane.Exchange.Obstruction.kernel_test
#check ThreePlane.Exchange.Obstruction.image_test
#print axioms ThreePlane.Exchange.Obstruction.image_test
#check ThreePlane.Exchange.CutField.conjugate_minors
#print axioms ThreePlane.Exchange.CutField.conjugate_minors
#check ThreePlane.Exchange.Block.Chart.common
#print axioms ThreePlane.Exchange.Block.Chart.common
#check ThreePlane.Exchange.Block.Chart.pointed_eq
#print axioms ThreePlane.Exchange.Block.Chart.pointed_eq
#check ThreePlane.Exchange.Block.Depends.of_mark
#print axioms ThreePlane.Exchange.Block.Depends.of_mark
#check ThreePlane.Exchange.PacketChart.ordinary_coordinates
#print axioms ThreePlane.Exchange.PacketChart.ordinary_coordinates
#check ThreePlane.Exchange.PacketChart.color_stable
#print axioms ThreePlane.Exchange.PacketChart.color_stable
#check ThreePlane.Exchange.PacketChart.color_specialize
#print axioms ThreePlane.Exchange.PacketChart.color_specialize
#check ThreePlane.Exchange.PacketChart.DivisorAt.depends_inside
#print axioms ThreePlane.Exchange.PacketChart.DivisorAt.depends_inside
#check ThreePlane.Exchange.PacketChart.DivisorAt.depends_outside
#print axioms ThreePlane.Exchange.PacketChart.DivisorAt.depends_outside
#check ThreePlane.Exchange.Branch.exterior_not_solvable
#print axioms ThreePlane.Exchange.Branch.exterior_not_solvable
#check ThreePlane.Exchange.PacketChart.ordinary_exterior
#print axioms ThreePlane.Exchange.PacketChart.ordinary_exterior
#check ThreePlane.Exchange.PacketChart.DivisorAt.exterior_dependent
#print axioms ThreePlane.Exchange.PacketChart.DivisorAt.exterior_dependent
#check ThreePlane.Exchange.Branch.Reservoir.exists_family
#print axioms ThreePlane.Exchange.Branch.Reservoir.exists_family
#check ThreePlane.Exchange.Branch.RankDivisor.at_left
#print axioms ThreePlane.Exchange.Branch.RankDivisor.at_left
#check ThreePlane.Exchange.Branch.RankDivisor.at_right
#print axioms ThreePlane.Exchange.Branch.RankDivisor.at_right
#check ThreePlane.Exchange.PacketChart.uniform_orientation
#print axioms ThreePlane.Exchange.PacketChart.uniform_orientation
#check ThreePlane.Exchange.PacketChart.swap_divisor
#print axioms ThreePlane.Exchange.PacketChart.swap_divisor
#check ThreePlane.Exchange.PacketChart.short_pair
#print axioms ThreePlane.Exchange.PacketChart.short_pair
#check ThreePlane.Exchange.PacketChart.Comparison.ordinary
#print axioms ThreePlane.Exchange.PacketChart.Comparison.ordinary
#check ThreePlane.Exchange.PacketChart.ShortPair.comparison
#print axioms ThreePlane.Exchange.PacketChart.ShortPair.comparison
#check ThreePlane.Exchange.PacketChart.color_inside_depends
#print axioms ThreePlane.Exchange.PacketChart.color_inside_depends
#check ThreePlane.Exchange.PacketChart.color_outside_depends
#print axioms ThreePlane.Exchange.PacketChart.color_outside_depends
#check ThreePlane.Exchange.PacketChart.specialize_inside
#print axioms ThreePlane.Exchange.PacketChart.specialize_inside
#check ThreePlane.Exchange.PacketChart.specialize_outside
#print axioms ThreePlane.Exchange.PacketChart.specialize_outside
#check ThreePlane.Exchange.PacketChart.nearest_inside
#print axioms ThreePlane.Exchange.PacketChart.nearest_inside
#check ThreePlane.Exchange.PacketChart.nearest_outside
#print axioms ThreePlane.Exchange.PacketChart.nearest_outside
#check ThreePlane.Exchange.PacketChart.shorter_inside
#print axioms ThreePlane.Exchange.PacketChart.shorter_inside
#check ThreePlane.Exchange.PacketChart.shorter_outside
#print axioms ThreePlane.Exchange.PacketChart.shorter_outside
#check ThreePlane.Exchange.PacketChart.test_inside
#print axioms ThreePlane.Exchange.PacketChart.test_inside
#check ThreePlane.Exchange.PacketChart.test_outside
#print axioms ThreePlane.Exchange.PacketChart.test_outside
#check ThreePlane.Exchange.PacketChart.has_rank_inside
#print axioms ThreePlane.Exchange.PacketChart.has_rank_inside
#check ThreePlane.Exchange.PacketChart.has_rank_outside
#print axioms ThreePlane.Exchange.PacketChart.has_rank_outside
#check ThreePlane.Exchange.Problem.has_rank_incidence
#print axioms ThreePlane.Exchange.Problem.has_rank_incidence
#check ThreePlane.Exchange.rankConstruction
#print axioms ThreePlane.Exchange.rankConstruction
#check ThreePlane.Exchange.Problem.full
#print axioms ThreePlane.Exchange.Problem.full
#check ThreePlane.Place.schubert_full
#print axioms ThreePlane.Place.schubert_full
#check ThreePlane.Place.schubert_chain
#print axioms ThreePlane.Place.schubert_chain
#check ThreePlane.Place.schubert_occurs_iff
#print axioms ThreePlane.Place.schubert_occurs_iff
#check ThreePlane.Place.schubert_classification
#print axioms ThreePlane.Place.schubert_classification
#check ThreePlane.Exchange.Wreath.Exact.bottom
#print axioms ThreePlane.Exchange.Wreath.Exact.bottom
#check ThreePlane.Exchange.Wreath.Exact.pairRank_fibers
#print axioms ThreePlane.Exchange.Wreath.Exact.pairRank_fibers
#check ThreePlane.Exchange.Wreath.Tower.unique
#print axioms ThreePlane.Exchange.Wreath.Tower.unique
#check ThreePlane.Exchange.Wreath.Tower.classifies
#print axioms ThreePlane.Exchange.Wreath.Tower.classifies
#check ThreePlane.Exchange.Wreath.Tower.rank
#print axioms ThreePlane.Exchange.Wreath.Tower.rank
#check ThreePlane.Exchange.Wreath.Tower.degree
#print axioms ThreePlane.Exchange.Wreath.Tower.degree
#check ThreePlane.Exchange.Wreath.Tower.profile_bound
#print axioms ThreePlane.Exchange.Wreath.Tower.profile_bound
#check ThreePlane.Exchange.Wreath.Full.tower
#print axioms ThreePlane.Exchange.Wreath.Full.tower
#check ThreePlane.Exchange.Wreath.Full.unique_reading
#print axioms ThreePlane.Exchange.Wreath.Full.unique_reading
#check ThreePlane.Exchange.Wreath.Full.tower_iff_reads
#print axioms ThreePlane.Exchange.Wreath.Full.tower_iff_reads
#check ThreePlane.Exchange.Wreath.Six.realizable
#print axioms ThreePlane.Exchange.Wreath.Six.realizable
#check ThreePlane.Exchange.Wreath.realize_list
#print axioms ThreePlane.Exchange.Wreath.realize_list
#check ThreePlane.Exchange.Wreath.Tower.pairData_iff
#print axioms ThreePlane.Exchange.Wreath.Tower.pairData_iff
#check ThreePlane.Exchange.Wreath.Tower.pairPartitions_iff
#print axioms ThreePlane.Exchange.Wreath.Tower.pairPartitions_iff
#check ThreePlane.Exchange.Wreath.Tower.alternative_count
#print axioms ThreePlane.Exchange.Wreath.Tower.alternative_count
#check ThreePlane.Exchange.Wreath.Alternative.realizable
#print axioms ThreePlane.Exchange.Wreath.Alternative.realizable
#check ThreePlane.Exchange.Wreath.Full.same_iff_partitionData
#print axioms ThreePlane.Exchange.Wreath.Full.same_iff_partitionData
#check ThreePlane.Exchange.Wreath.Full.same_iff_pairs_order
#print axioms ThreePlane.Exchange.Wreath.Full.same_iff_pairs_order
#check ThreePlane.Exchange.Wreath.Tower.order
#print axioms ThreePlane.Exchange.Wreath.Tower.order
#check ThreePlane.Exchange.Wreath.Tower.expansion_order
#print axioms ThreePlane.Exchange.Wreath.Tower.expansion_order
#check ThreePlane.Exchange.Wreath.Exact.image_coordinates
#print axioms ThreePlane.Exchange.Wreath.Exact.image_coordinates
#check ThreePlane.Exchange.Wreath.expandSix_order
#print axioms ThreePlane.Exchange.Wreath.expandSix_order
#check ThreePlane.Exchange.Wreath.order_separates
#print axioms ThreePlane.Exchange.Wreath.order_separates
#check ThreePlane.Exchange.Wreath.exchange_count
#print axioms ThreePlane.Exchange.Wreath.exchange_count
#check ThreePlane.Exchange.Wreath.base_count
#print axioms ThreePlane.Exchange.Wreath.base_count
#check ThreePlane.Exchange.Wreath.towerCounts_injective
#print axioms ThreePlane.Exchange.Wreath.towerCounts_injective
#check ThreePlane.Exchange.Wreath.decodeCounts_eq_some_iff
#print axioms ThreePlane.Exchange.Wreath.decodeCounts_eq_some_iff
#check ThreePlane.Exchange.Wreath.decodeCounts_eq_none_iff
#print axioms ThreePlane.Exchange.Wreath.decodeCounts_eq_none_iff
#check ThreePlane.Exchange.Wreath.Tower.counts_classify
#print axioms ThreePlane.Exchange.Wreath.Tower.counts_classify
#check ThreePlane.Exchange.Wreath.Tower.decodeCounts
#print axioms ThreePlane.Exchange.Wreath.Tower.decodeCounts
#check ThreePlane.Exchange.Wreath.decodeCounts_eq_none_iff_no_tower
#print axioms ThreePlane.Exchange.Wreath.decodeCounts_eq_none_iff_no_tower
#check ThreePlane.Exchange.Wreath.Exact.family_same
#print axioms ThreePlane.Exchange.Wreath.Exact.family_same
#check ThreePlane.Exchange.Wreath.Exact.order_step
#print axioms ThreePlane.Exchange.Wreath.Exact.order_step
#check ThreePlane.Exchange.Wreath.Exact.strict_exchanges
#print axioms ThreePlane.Exchange.Wreath.Exact.strict_exchanges
#check ThreePlane.Exchange.Wreath.Numbering.orbit
#print axioms ThreePlane.Exchange.Wreath.Numbering.orbit
#check ThreePlane.Exchange.Wreath.Numbering.remove_step
#print axioms ThreePlane.Exchange.Wreath.Numbering.remove_step
#check ThreePlane.Exchange.Wreath.CutNumber.lift
#print axioms ThreePlane.Exchange.Wreath.CutNumber.lift
#check ThreePlane.Exchange.Wreath.Numbering.ordered
#print axioms ThreePlane.Exchange.Wreath.Numbering.ordered
#check ThreePlane.Exchange.Wreath.Numbering.counts
#print axioms ThreePlane.Exchange.Wreath.Numbering.counts
#check ThreePlane.Exchange.Wreath.Numbering.distribution
#print axioms ThreePlane.Exchange.Wreath.Numbering.distribution
#check ThreePlane.Exchange.Wreath.tower_of_shape
#print axioms ThreePlane.Exchange.Wreath.tower_of_shape
#check ThreePlane.Exchange.Wreath.decode_flags
#print axioms ThreePlane.Exchange.Wreath.decode_flags
#check ThreePlane.Exchange.Wreath.decode_incidence
#print axioms ThreePlane.Exchange.Wreath.decode_incidence
#check ThreePlane.Exchange.Wreath.decode_reading
#print axioms ThreePlane.Exchange.Wreath.decode_reading
#check ThreePlane.Exchange.Wreath.flagCounts_classify
#print axioms ThreePlane.Exchange.Wreath.flagCounts_classify
#check ThreePlane.Exchange.Problem.stairs
#print axioms ThreePlane.Exchange.Problem.stairs
#check ThreePlane.Exchange.Problem.compare_marks_of_offset
#print axioms ThreePlane.Exchange.Problem.compare_marks_of_offset
#check ThreePlane.Exchange.Problem.numbering
#print axioms ThreePlane.Exchange.Problem.numbering
#check ThreePlane.Place.schubert_tower
#print axioms ThreePlane.Place.schubert_tower
#check ThreePlane.Place.schubert_recovery
#print axioms ThreePlane.Place.schubert_recovery
#check ThreePlane.Exchange.Triple.stable_three
#print axioms ThreePlane.Exchange.Triple.stable_three
#check ThreePlane.Exchange.Triple.combined_excess
#print axioms ThreePlane.Exchange.Triple.combined_excess
#check ThreePlane.Exchange.Triple.motion
#print axioms ThreePlane.Exchange.Triple.motion
#check ThreePlane.Exchange.Triple.excess_bound
#print axioms ThreePlane.Exchange.Triple.excess_bound
#check ThreePlane.Exchange.Triple.lower_bound
#print axioms ThreePlane.Exchange.Triple.lower_bound
#check ThreePlane.Exchange.Triple.upper_bound
#print axioms ThreePlane.Exchange.Triple.upper_bound
#check ThreePlane.Exchange.Triple.formula
#print axioms ThreePlane.Exchange.Triple.formula
#check ThreePlane.Exchange.Triple.two_zeros
#print axioms ThreePlane.Exchange.Triple.two_zeros
#check ThreePlane.Exchange.Triple.lower_zero
#print axioms ThreePlane.Exchange.Triple.lower_zero
#check ThreePlane.Exchange.Triple.cross
#print axioms ThreePlane.Exchange.Triple.cross
#check ThreePlane.Exchange.Problem.isosceles_rk
#print axioms ThreePlane.Exchange.Problem.isosceles_rk
#check ThreePlane.Exchange.Problem.triple_rk
#print axioms ThreePlane.Exchange.Problem.triple_rk
#check ThreePlane.Exchange.packet_bridge_field
#print axioms ThreePlane.Exchange.packet_bridge_field
#check ThreePlane.Exchange.packet_bridge_three
#print axioms ThreePlane.Exchange.packet_bridge_three
#check ThreePlane.Exchange.Letters.Johnson.lift_corrected
#print axioms ThreePlane.Exchange.Letters.Johnson.lift_corrected
#check ThreePlane.Exchange.Letters.Johnson.lift
#print axioms ThreePlane.Exchange.Letters.Johnson.lift
#check ThreePlane.Exchange.Letters.Johnson.corner
#print axioms ThreePlane.Exchange.Letters.Johnson.corner
#check ThreePlane.Exchange.Letters.Johnson.induced_iff
#print axioms ThreePlane.Exchange.Letters.Johnson.induced_iff
#check ThreePlane.Exchange.Letters.Johnson.Preserves.alternative
#print axioms ThreePlane.Exchange.Letters.Johnson.Preserves.alternative
#check ThreePlane.Exchange.Letters.Johnson.mirror_outside
#print axioms ThreePlane.Exchange.Letters.Johnson.mirror_outside
#check ThreePlane.Exchange.Triple.rigid_line
#print axioms ThreePlane.Exchange.Triple.rigid_line
#check ThreePlane.Exchange.Triple.relative_zero
#print axioms ThreePlane.Exchange.Triple.relative_zero
#check ThreePlane.Exchange.Triple.Lift.intertwine
#print axioms ThreePlane.Exchange.Triple.Lift.intertwine
#check ThreePlane.Exchange.Reduction.mark_iff
#print axioms ThreePlane.Exchange.Reduction.mark_iff
#check ThreePlane.Exchange.Reduction.triple_test
#print axioms ThreePlane.Exchange.Reduction.triple_test
#check ThreePlane.Exchange.Reduction.triple_fix
#print axioms ThreePlane.Exchange.Reduction.triple_fix
#check ThreePlane.Exchange.Wreath.Anchors.descend
#print axioms ThreePlane.Exchange.Wreath.Anchors.descend
#check ThreePlane.Exchange.Wreath.Anchors.local_letter
#print axioms ThreePlane.Exchange.Wreath.Anchors.local_letter
#check ThreePlane.Exchange.Wreath.Numbering.lift_of_anchors
#print axioms ThreePlane.Exchange.Wreath.Numbering.lift_of_anchors
#check ThreePlane.Exchange.Reduction.mixed_corner
#print axioms ThreePlane.Exchange.Reduction.mixed_corner
#check ThreePlane.Exchange.Reduction.triangle_at
#print axioms ThreePlane.Exchange.Reduction.triangle_at
#check ThreePlane.Exchange.Problem.anchors
#print axioms ThreePlane.Exchange.Problem.anchors
#check ThreePlane.Exchange.Problem.rankTable
#print axioms ThreePlane.Exchange.Problem.rankTable
#check ThreePlane.Exchange.ByRanks.congr
#print axioms ThreePlane.Exchange.ByRanks.congr
#check ThreePlane.Exchange.AllIntersections.small
#print axioms ThreePlane.Exchange.AllIntersections.small
#check ThreePlane.Exchange.flag_rank_table
#print axioms ThreePlane.Exchange.flag_rank_table
#check ThreePlane.Exchange.incidence_rank_table
#print axioms ThreePlane.Exchange.incidence_rank_table
#check ThreePlane.Place.schubert_rank_table
#print axioms ThreePlane.Place.schubert_rank_table
#check ThreePlane.Exchange.Wreath.Tower.pair_index
#print axioms ThreePlane.Exchange.Wreath.Tower.pair_index
#check ThreePlane.Exchange.Wreath.Tower.pair_closed_iff
#print axioms ThreePlane.Exchange.Wreath.Tower.pair_closed_iff
#check ThreePlane.Exchange.Wreath.Tower.pairs_suffice
#print axioms ThreePlane.Exchange.Wreath.Tower.pairs_suffice
#check ThreePlane.Exchange.Wreath.Tower.member
#print axioms ThreePlane.Exchange.Wreath.Tower.member
#check ThreePlane.Exchange.Wreath.Tower.triple_closed
#print axioms ThreePlane.Exchange.Wreath.Tower.triple_closed
#check ThreePlane.Exchange.Wreath.Full.triples_suffice
#print axioms ThreePlane.Exchange.Wreath.Full.triples_suffice
#check ThreePlane.Exchange.Wreath.flag_pair_closure
#print axioms ThreePlane.Exchange.Wreath.flag_pair_closure
#check ThreePlane.Exchange.Wreath.incidence_pair_closure
#print axioms ThreePlane.Exchange.Wreath.incidence_pair_closure
#check ThreePlane.Exchange.Wreath.decoded_pair_index
#print axioms ThreePlane.Exchange.Wreath.decoded_pair_index
#check ThreePlane.Exchange.Wreath.Numbering.coordinates
#print axioms ThreePlane.Exchange.Wreath.Numbering.coordinates
#check ThreePlane.Exchange.Wreath.Exact.mixed_triple
#print axioms ThreePlane.Exchange.Wreath.Exact.mixed_triple
#check ThreePlane.Exchange.Wreath.Coordinates.subset_coordinates
#print axioms ThreePlane.Exchange.Wreath.Coordinates.subset_coordinates
#check ThreePlane.Exchange.Wreath.Coordinates.layer
#print axioms ThreePlane.Exchange.Wreath.Coordinates.layer
#check ThreePlane.Exchange.Wreath.Coordinates.triple_layer
#print axioms ThreePlane.Exchange.Wreath.Coordinates.triple_layer
#check ThreePlane.Exchange.Wreath.Tower.table
#print axioms ThreePlane.Exchange.Wreath.Tower.table
#check ThreePlane.Exchange.Wreath.OneBit.complete_iff
#print axioms ThreePlane.Exchange.Wreath.OneBit.complete_iff
#check ThreePlane.Exchange.Wreath.optimal_tests
#print axioms ThreePlane.Exchange.Wreath.optimal_tests
#check ThreePlane.Exchange.Wreath.test_lower_bound
#print axioms ThreePlane.Exchange.Wreath.test_lower_bound
#check ThreePlane.Exchange.Wreath.minimal_tests_iff
#print axioms ThreePlane.Exchange.Wreath.minimal_tests_iff
#check ThreePlane.Exchange.Wreath.QueryTree.lower_bound
#print axioms ThreePlane.Exchange.Wreath.QueryTree.lower_bound
#check ThreePlane.Exchange.Wreath.QueryTree.distinct_lower_bound
#print axioms ThreePlane.Exchange.Wreath.QueryTree.distinct_lower_bound
#check ThreePlane.Exchange.Wreath.QueryTree.lower_everywhere
#print axioms ThreePlane.Exchange.Wreath.QueryTree.lower_everywhere
#check ThreePlane.Exchange.Wreath.optimal_tree
#print axioms ThreePlane.Exchange.Wreath.optimal_tree
#check ThreePlane.Exchange.Wreath.BitTable.optimal
#print axioms ThreePlane.Exchange.Wreath.BitTable.optimal
#check ThreePlane.Exchange.Wreath.BitTable.adaptive
#print axioms ThreePlane.Exchange.Wreath.BitTable.adaptive
#check ThreePlane.Exchange.Wreath.Tower.optimal
#print axioms ThreePlane.Exchange.Wreath.Tower.optimal
#check ThreePlane.Exchange.Wreath.decoded_test_count
#print axioms ThreePlane.Exchange.Wreath.decoded_test_count
#check ThreePlane.Exchange.Wreath.Tower.normalizer_index
#print axioms ThreePlane.Exchange.Wreath.Tower.normalizer_index
#check ThreePlane.Exchange.Wreath.Tower.conjugates
#print axioms ThreePlane.Exchange.Wreath.Tower.conjugates
#check ThreePlane.Exchange.Wreath.Tower.normal_in_pairClosure_iff
#print axioms ThreePlane.Exchange.Wreath.Tower.normal_in_pairClosure_iff
#check ThreePlane.Exchange.Wreath.decoded_normalizer
#print axioms ThreePlane.Exchange.Wreath.decoded_normalizer
#check ThreePlane.Exchange.Wreath.Exact.fiber_same
#print axioms ThreePlane.Exchange.Wreath.Exact.fiber_same
#check ThreePlane.Exchange.Wreath.Numbering.unique
#print axioms ThreePlane.Exchange.Wreath.Numbering.unique
#check ThreePlane.Exchange.Wreath.Numbering.identify
#print axioms ThreePlane.Exchange.Wreath.Numbering.identify
#check ThreePlane.Exchange.Wreath.Numbering.identical
#print axioms ThreePlane.Exchange.Wreath.Numbering.identical
#check ThreePlane.Exchange.Wreath.OrderedNumbers.label
#print axioms ThreePlane.Exchange.Wreath.OrderedNumbers.label
#check ThreePlane.Exchange.Wreath.Tower.normalizer
#print axioms ThreePlane.Exchange.Wreath.Tower.normalizer
#check ThreePlane.Exchange.Wreath.Tower.symmetric_index
#print axioms ThreePlane.Exchange.Wreath.Tower.symmetric_index
#check ThreePlane.Exchange.Wreath.Numbering.conjugates
#print axioms ThreePlane.Exchange.Wreath.Numbering.conjugates
#check ThreePlane.Exchange.Wreath.OrderedNumbers.compatible_count
#print axioms ThreePlane.Exchange.Wreath.OrderedNumbers.compatible_count
#check ThreePlane.Exchange.Wreath.OrderedNumbers.mem_compatible
#print axioms ThreePlane.Exchange.Wreath.OrderedNumbers.mem_compatible
#check ThreePlane.Exchange.Wreath.OrderedNumbers.identify
#print axioms ThreePlane.Exchange.Wreath.OrderedNumbers.identify
#check ThreePlane.Exchange.Wreath.ordered_flag_numbers
#print axioms ThreePlane.Exchange.Wreath.ordered_flag_numbers
#check ThreePlane.Exchange.Wreath.decoded_subgroups
#print axioms ThreePlane.Exchange.Wreath.decoded_subgroups
#check ThreePlane.Exchange.Letters.Johnson.intrinsic
#print axioms ThreePlane.Exchange.Letters.Johnson.intrinsic
#check ThreePlane.Exchange.Letters.Johnson.normalizer_preserves
#print axioms ThreePlane.Exchange.Letters.Johnson.normalizer_preserves
#check ThreePlane.Place.schubert_rank_queries
#print axioms ThreePlane.Place.schubert_rank_queries
#check ThreePlane.Exchange.SameAction.of_inclusions
#print axioms ThreePlane.Exchange.SameAction.of_inclusions
#check ThreePlane.Exchange.SameAction.of_image_iff
#print axioms ThreePlane.Exchange.SameAction.of_image_iff
#check ThreePlane.Exchange.SameRanks.of_fieldImage
#print axioms ThreePlane.Exchange.SameRanks.of_fieldImage
#check ThreePlane.Exchange.SameRanks.flag_action
#print axioms ThreePlane.Exchange.SameRanks.flag_action
#check ThreePlane.Exchange.extend_flag_ranks
#print axioms ThreePlane.Exchange.extend_flag_ranks
#check ThreePlane.Exchange.closed_flag_comparison
#print axioms ThreePlane.Exchange.closed_flag_comparison
#check ThreePlane.Exchange.arithmetic_flag_rank_table
#print axioms ThreePlane.Exchange.arithmetic_flag_rank_table
#check ThreePlane.Exchange.flag_extension
#print axioms ThreePlane.Exchange.flag_extension
#check ThreePlane.Exchange.flag_constants_profile
#print axioms ThreePlane.Exchange.flag_constants_profile
#check ThreePlane.Exchange.flag_constants
#print axioms ThreePlane.Exchange.flag_constants
#check ThreePlane.Exchange.incidence_flag_ranks
#print axioms ThreePlane.Exchange.incidence_flag_ranks
#check ThreePlane.Exchange.arithmetic_incidence_rank_table
#print axioms ThreePlane.Exchange.arithmetic_incidence_rank_table
#check ThreePlane.Exchange.incidence_constants_of_flags
#print axioms ThreePlane.Exchange.incidence_constants_of_flags
#check ThreePlane.Exchange.incidence_constants
#print axioms ThreePlane.Exchange.incidence_constants
#check ThreePlane.Place.arithmetic_degree
#print axioms ThreePlane.Place.arithmetic_degree
#check ThreePlane.Place.arithmetic_of_shape
#print axioms ThreePlane.Place.arithmetic_of_shape
#check ThreePlane.Place.arithmetic_full
#print axioms ThreePlane.Place.arithmetic_full
#check ThreePlane.Place.arithmetic_tower
#print axioms ThreePlane.Place.arithmetic_tower
#check ThreePlane.Place.arithmetic_decode_flags
#print axioms ThreePlane.Place.arithmetic_decode_flags
#check ThreePlane.Place.arithmetic_decode_incidence
#print axioms ThreePlane.Place.arithmetic_decode_incidence
#check ThreePlane.Place.arithmetic_fixed_constants
#print axioms ThreePlane.Place.arithmetic_fixed_constants
#check ThreePlane.Place.arithmetic_kernel
#print axioms ThreePlane.Place.arithmetic_kernel
#check ThreePlane.Place.arithmetic_regular
#print axioms ThreePlane.Place.arithmetic_regular
#check ThreePlane.Place.arithmetic_splitting
#print axioms ThreePlane.Place.arithmetic_splitting
#check ThreePlane.Place.arithmetic_rank_queries
#print axioms ThreePlane.Place.arithmetic_rank_queries
#check ThreePlane.Place.arithmetic_classification
#print axioms ThreePlane.Place.arithmetic_classification
#check ThreePlane.Place.arithmetic_occurs_iff
#print axioms ThreePlane.Place.arithmetic_occurs_iff
#check ThreePlane.Place.arithmetic_recovery
#print axioms ThreePlane.Place.arithmetic_recovery
#check ThreePlane.Place.arithmetic_independent
#print axioms ThreePlane.Place.arithmetic_independent
#check ThreePlane.Place.arithmetic_intersection
#print axioms ThreePlane.Place.arithmetic_intersection
#check ThreePlane.Exchange.Wreath.Unordered.interval
#print axioms ThreePlane.Exchange.Wreath.Unordered.interval
#check ThreePlane.Exchange.Wreath.Unordered.high_middle
#print axioms ThreePlane.Exchange.Wreath.Unordered.high_middle
#check ThreePlane.Exchange.Wreath.Unordered.high_last
#print axioms ThreePlane.Exchange.Wreath.Unordered.high_last
#check ThreePlane.Exchange.Wreath.Unordered.no_second
#print axioms ThreePlane.Exchange.Wreath.Unordered.no_second
#check ThreePlane.Exchange.Wreath.Unordered.no_tail
#print axioms ThreePlane.Exchange.Wreath.Unordered.no_tail
#check ThreePlane.Exchange.Wreath.Unordered.two_bounds
#print axioms ThreePlane.Exchange.Wreath.Unordered.two_bounds
#check ThreePlane.Exchange.Wreath.Unordered.repeated_only
#print axioms ThreePlane.Exchange.Wreath.Unordered.repeated_only
#check ThreePlane.Exchange.Wreath.Unordered.fits_bag
#print axioms ThreePlane.Exchange.Wreath.Unordered.fits_bag
#check ThreePlane.Exchange.Wreath.Unordered.head
#print axioms ThreePlane.Exchange.Wreath.Unordered.head
#check ThreePlane.Exchange.Wreath.Unordered.injective
#print axioms ThreePlane.Exchange.Wreath.Unordered.injective
#check ThreePlane.Exchange.Wreath.Unordered.iff_expand
#print axioms ThreePlane.Exchange.Wreath.Unordered.iff_expand
#check ThreePlane.Exchange.Wreath.Unordered.pick_correct
#print axioms ThreePlane.Exchange.Wreath.Unordered.pick_correct
#check ThreePlane.Exchange.Wreath.Unordered.peel_correct
#print axioms ThreePlane.Exchange.Wreath.Unordered.peel_correct
#check ThreePlane.Exchange.Wreath.Unordered.decode_correct
#print axioms ThreePlane.Exchange.Wreath.Unordered.decode_correct
#check ThreePlane.Exchange.Wreath.Unordered.decode_expanded
#print axioms ThreePlane.Exchange.Wreath.Unordered.decode_expanded
#check ThreePlane.Exchange.Wreath.Unordered.decode_none
#print axioms ThreePlane.Exchange.Wreath.Unordered.decode_none
#check ThreePlane.Exchange.Wreath.Unordered.proposals_bound
#print axioms ThreePlane.Exchange.Wreath.Unordered.proposals_bound
#check ThreePlane.Exchange.Wreath.Tower.unordered_iff
#print axioms ThreePlane.Exchange.Wreath.Tower.unordered_iff
#check ThreePlane.Exchange.Wreath.Tower.unordered_order
#print axioms ThreePlane.Exchange.Wreath.Tower.unordered_order
#check ThreePlane.Exchange.Wreath.Tower.unordered_alternatives
#print axioms ThreePlane.Exchange.Wreath.Tower.unordered_alternatives
#check ThreePlane.Exchange.Wreath.Tower.unordered_count
#print axioms ThreePlane.Exchange.Wreath.Tower.unordered_count
#check ThreePlane.Exchange.Wreath.towerStats_eq
#print axioms ThreePlane.Exchange.Wreath.towerStats_eq
#check ThreePlane.Exchange.Wreath.towerTwos_eq
#print axioms ThreePlane.Exchange.Wreath.towerTwos_eq
#check ThreePlane.Exchange.Wreath.compress_eq_some_iff
#print axioms ThreePlane.Exchange.Wreath.compress_eq_some_iff
#check ThreePlane.Exchange.Wreath.compress_eq_none_iff
#print axioms ThreePlane.Exchange.Wreath.compress_eq_none_iff
#check ThreePlane.Exchange.Wreath.compress_eq_none_iff_no_tower
#print axioms ThreePlane.Exchange.Wreath.compress_eq_none_iff_no_tower
#check ThreePlane.Exchange.Wreath.Tower.compress
#print axioms ThreePlane.Exchange.Wreath.Tower.compress
#check ThreePlane.Exchange.Wreath.twos_separate
#print axioms ThreePlane.Exchange.Wreath.twos_separate
#check ThreePlane.Exchange.Wreath.Tower.pairs_twos_iff
#print axioms ThreePlane.Exchange.Wreath.Tower.pairs_twos_iff
#check ThreePlane.Exchange.Wreath.Full.same_iff_pairs_twos
#print axioms ThreePlane.Exchange.Wreath.Full.same_iff_pairs_twos
#check ThreePlane.Exchange.Wreath.decodeUnordered_eq_some_iff
#print axioms ThreePlane.Exchange.Wreath.decodeUnordered_eq_some_iff
#check ThreePlane.Exchange.Wreath.decodeUnordered_eq_none_iff
#print axioms ThreePlane.Exchange.Wreath.decodeUnordered_eq_none_iff
#check ThreePlane.Exchange.Wreath.decodeUnordered_eq_none_iff_no_tower
#print axioms ThreePlane.Exchange.Wreath.decodeUnordered_eq_none_iff_no_tower
#check ThreePlane.Exchange.Wreath.Tower.decode_unordered
#print axioms ThreePlane.Exchange.Wreath.Tower.decode_unordered
#check ThreePlane.Exchange.Wreath.Tower.unordered_twos
#print axioms ThreePlane.Exchange.Wreath.Tower.unordered_twos
#check ThreePlane.Place.schubert_unordered_compare
#print axioms ThreePlane.Place.schubert_unordered_compare
#check ThreePlane.Place.schubert_unordered
#print axioms ThreePlane.Place.schubert_unordered
#check ThreePlane.Place.schubert_decode_unordered
#print axioms ThreePlane.Place.schubert_decode_unordered
#check ThreePlane.Place.schubert_unordered_iff
#print axioms ThreePlane.Place.schubert_unordered_iff
#check ThreePlane.Place.schubert_unordered_none
#print axioms ThreePlane.Place.schubert_unordered_none
#check ThreePlane.Place.arithmetic_regular_realization
#print axioms ThreePlane.Place.arithmetic_regular_realization
#check ThreePlane.Place.arithmetic_splitting_degree
#print axioms ThreePlane.Place.arithmetic_splitting_degree
#check ThreePlane.Exchange.Wreath.Intervals.class_mul
#print axioms ThreePlane.Exchange.Wreath.Intervals.class_mul
#check ThreePlane.Exchange.Wreath.Intervals.block_le
#print axioms ThreePlane.Exchange.Wreath.Intervals.block_le
#check ThreePlane.Exchange.Wreath.Intervals.block_rel
#print axioms ThreePlane.Exchange.Wreath.Intervals.block_rel
#check ThreePlane.Exchange.Wreath.Intervals.fieldIso
#print axioms ThreePlane.Exchange.Wreath.Intervals.fieldIso
#check ThreePlane.Exchange.Wreath.Intervals.atBlock_fixing
#print axioms ThreePlane.Exchange.Wreath.Intervals.atBlock_fixing
#check ThreePlane.Exchange.Wreath.Intervals.block_degree
#print axioms ThreePlane.Exchange.Wreath.Intervals.block_degree
#check ThreePlane.Exchange.Wreath.Intervals.degree_mul
#print axioms ThreePlane.Exchange.Wreath.Intervals.degree_mul
#check ThreePlane.Exchange.Wreath.Intervals.comparable
#print axioms ThreePlane.Exchange.Wreath.Intervals.comparable
#check ThreePlane.Exchange.Wreath.Intervals.all_degrees
#print axioms ThreePlane.Exchange.Wreath.Intervals.all_degrees
#check ThreePlane.Exchange.Wreath.Intervals.degrees
#print axioms ThreePlane.Exchange.Wreath.Intervals.degrees
#check ThreePlane.Exchange.Wreath.Intervals.half_iff
#print axioms ThreePlane.Exchange.Wreath.Intervals.half_iff
#check ThreePlane.Exchange.Wreath.Intervals.automorphisms
#print axioms ThreePlane.Exchange.Wreath.Intervals.automorphisms
#check ThreePlane.Exchange.Wreath.Tower.sizes_iff
#print axioms ThreePlane.Exchange.Wreath.Tower.sizes_iff
#check ThreePlane.Exchange.Wreath.sizes_chain
#print axioms ThreePlane.Exchange.Wreath.sizes_chain
#check ThreePlane.Exchange.Wreath.Tower.sizes_sorted
#print axioms ThreePlane.Exchange.Wreath.Tower.sizes_sorted
#check ThreePlane.Exchange.Wreath.Tower.normal_bound
#print axioms ThreePlane.Exchange.Wreath.Tower.normal_bound
#check ThreePlane.Exchange.Wreath.Tower.normal_index
#print axioms ThreePlane.Exchange.Wreath.Tower.normal_index
#check ThreePlane.Exchange.Wreath.Tower.normal_iff
#print axioms ThreePlane.Exchange.Wreath.Tower.normal_iff
#check ThreePlane.Exchange.Wreath.Tower.proper_normal_iff
#print axioms ThreePlane.Exchange.Wreath.Tower.proper_normal_iff
#check ThreePlane.Exchange.Wreath.Tower.normalClosure_index
#print axioms ThreePlane.Exchange.Wreath.Tower.normalClosure_index
#check ThreePlane.Exchange.Wreath.Tower.fixed_count
#print axioms ThreePlane.Exchange.Wreath.Tower.fixed_count
#check ThreePlane.Place.solutionField_eq
#print axioms ThreePlane.Place.solutionField_eq
#check ThreePlane.Place.solutionField_degree
#print axioms ThreePlane.Place.solutionField_degree
#check ThreePlane.Place.solutionInterval
#print axioms ThreePlane.Place.solutionInterval
#check ThreePlane.Place.solution_chain
#print axioms ThreePlane.Place.solution_chain
#check ThreePlane.Place.solution_unique
#print axioms ThreePlane.Place.solution_unique
#check ThreePlane.Place.solution_degrees
#print axioms ThreePlane.Place.solution_degrees
#check ThreePlane.Place.solution_degree_mem
#print axioms ThreePlane.Place.solution_degree_mem
#check ThreePlane.Place.solution_quadratic
#print axioms ThreePlane.Place.solution_quadratic
#check ThreePlane.Place.solution_galois_iff
#print axioms ThreePlane.Place.solution_galois_iff
#check ThreePlane.Place.solution_galois
#print axioms ThreePlane.Place.solution_galois
#check ThreePlane.Place.solution_automorphisms
#print axioms ThreePlane.Place.solution_automorphisms
#check ThreePlane.Place.schubert_solution_field
#print axioms ThreePlane.Place.schubert_solution_field
#check ThreePlane.Place.solution_automorphisms_row
#print axioms ThreePlane.Place.solution_automorphisms_row
#check ThreePlane.Exchange.Wreath.Tower.fixed_count_valency
#print axioms ThreePlane.Exchange.Wreath.Tower.fixed_count_valency
