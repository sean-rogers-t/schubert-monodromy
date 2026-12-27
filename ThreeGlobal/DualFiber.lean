module

public import ThreeGlobal.DualLength
public import ThreeGlobal.DualDivisor

/-!
# Geometric Schubert fibers over flag divisors

The rank of the special algebra counts length, while its characters count
distinct planes. With at most one lost point these two numbers classify the
whole fiber up to an isomorphism over the specified algebraically closed
field. The resulting comparison of dual fibers need not be canonical.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Duality

open ThreePlane.Bridge ThreePlane.Frame ThreePlane.Cover ThreePlane.Trait
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Module
open scoped TensorProduct

variable {L : Type} [Field L]

/-- Pasting the trait chart and the test field pullback gives the
base-changed algebra and its actual map to the test field's spectrum. -/
theorem chart_fiber_iso {X Y : Scheme.{0}} {f : X ⟶ Y} {b : Y}
    {S : Type} [CommRing S] [Algebra (Ring b) S] [Algebra (Ring b) L]
    (C : Chart f b S) {y : Spec ↧L ⟶ Y} (hy : point b L = y) :
    ∃ e : pullback f y ≅ Spec ↧(L ⊗[Ring b] S),
      e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap L (L ⊗[Ring b] S))) =
        pullback.snd f y := by
  subst y
  let g := Spec.map (CommRingCat.ofHom (algebraMap (Ring b) S))
  let v := Spec.map (CommRingCat.ofHom (algebraMap (Ring b) L))
  let pb := (IsPullback.of_hasPullback g v).paste_horiz C.pb
  refine ⟨pb.isoPullback.symm ≪≫ pullbackSymmetry g v ≪≫ pullbackSpecIso (Ring b) L S, ?_⟩
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc,
    pullbackSpecIso_hom_fst', pullbackSymmetry_hom_comp_fst]
  exact pb.isoPullback.inv_comp_eq.mpr pb.isoPullback_hom_snd.symm

/-- Transfer a presentation of an affine scheme over `L` across a change
of its coordinate algebra by an `L`-algebra equivalence. -/
theorem change_algebra {X : Scheme.{0}} {u : X ⟶ Spec ↧L}
    {A B : Type} [CommRing A] [CommRing B] [Algebra L A] [Algebra L B]
    (i : X ≅ Spec ↧A) (hi : i.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap L A)) = u)
    (e : A ≃ₐ[L] B) :
    ∃ j : X ≅ Spec ↧B, j.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap L B)) = u := by
  let j : Spec ↧A ≅ Spec ↧B := Scheme.Spec.mapIso e.symm.toRingEquiv.toCommRingCatIso.op
  refine ⟨i ≪≫ j, ?_⟩
  rw [Iso.trans_hom, Category.assoc, show j.hom ≫ _ = _ from spec_over e.symm.toAlgHom, hi]

variable {K ι : Type} [Field K] [Algebra K L] {n k m : ℕ}
    {a : ι → Fin k → ℕ} {x : ↥(strictIndices ι n) → L}

/-- The scheme fiber at the given coordinates of the full flag cells. -/
abbrev specialFiber (K : Type) [Field K] [Algebra K L] (m : ℕ)
    (a : ι → Fin k → ℕ) (x : ↥(strictIndices ι n) → L) :=
  pullback (schubertMap K n m a) (Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom))

/-- The structure morphism of this fiber over the chosen field. -/
abbrev specialProjection (K : Type) [Field K] [Algebra K L] (m : ℕ)
    (a : ι → Fin k → ℕ) (x : ↥(strictIndices ι n) → L) : specialFiber K m a x ⟶ Spec ↧L :=
  pullback.snd (schubertMap K n m a) (Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom))

/-- Number of planes over the algebraic closure of the cell function field. -/
abbrev genericDegree (K : Type) [Field K] (n m : ℕ) (a : ι → Fin k → ℕ) :=
  Nat.card ↥(solutions (geometricCell K ι n) a m)

variable [CharZero K] [Fintype ι] [IsAlgClosed L] (s : Shape a n m)
    (p : ∃ H, Solution (geometricCell K ι n) a m H)

section AllRanks

variable (ht : (aeval (R := K) x).ker.height = 1)
include s p ht

/-- In every rank there is a finite algebra for the entire scheme fiber.
Its dimension is the generic degree and its characters count the special
planes. Both comparisons hold for this same algebra. -/
theorem special_fiber_model :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra L A),
      Module.Finite L A ∧ finrank L A = genericDegree K n m a ∧
      Nat.card (A →ₐ[L] L) = Nat.card ↥(solutions (cellFrame (cellOver L x)) a m) ∧
      ∃ e : specialFiber K m a x ≅ Spec ↧A,
        e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap L A)) = specialProjection K m a x := by
  let y := (aeval (R := K) x).toRingHom
  let b := affine_prime y
  obtain ⟨_, _, he⟩ := affine_special y
  obtain ⟨S, _, _, _, _, _, _, ⟨C⟩⟩ := normal_trait_all s p b
    (by rw [affine_prime_ideal]; exact ht)
  have hs := specRows y (rowSpans_aeval x a m)
  rw [← he] at hs
  refine ⟨L ⊗[Ring b] S, inferInstance, inferInstance, inferInstance,
    (generic_card_eq_special_finrank L s C).symm,
    Nat.card_congr ((specialAlgebra C L).planes hs s.size), ?_⟩
  exact chart_fiber_iso C he

/-- With no loss of points the fiber is a disjoint union of copies of
`Spec L`, with the isomorphism over `Spec L`. -/
theorem fiber_iso_of_no_drop
    (h : genericDegree K n m a = Nat.card ↥(solutions (cellFrame (cellOver L x)) a m)) :
    let d := genericDegree K n m a
    ∃ e : specialFiber K m a x ≅ Spec ↧(Fin d → L),
      e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap L (Fin d → L))) =
        specialProjection K m a x := by
  obtain ⟨A, _, _, _, hlen, hpts, e, he⟩ := special_fiber_model s p ht
  have hc := hpts.trans h.symm
  let i := ordinaryEquiv (no_first_of_card_eq_finrank (hc.trans hlen.symm))
  let := Fintype.ofFinite (A →ₐ[L] L)
  let j := Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans hc)
  exact change_algebra e he (i.trans (AlgEquiv.piCongrLeft' L (fun _ => L) j))

/-- In any rank, losing exactly one distinct plane forces a single double
point and `d - 2` reduced points on the original scheme fiber. -/
theorem fiber_iso_of_drop_one
    (h : genericDegree K n m a = Nat.card ↥(solutions (cellFrame (cellOver L x)) a m) + 1) :
    let d := genericDegree K n m a
    ∃ e : specialFiber K m a x ≅ Spec ↧(DualNumber L × (Fin (d - 2) → L)),
      e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap L (DualNumber L × (Fin (d - 2) → L)))) =
        specialProjection K m a x := by
  obtain ⟨A, _, _, _, hlen, hpts, e, he⟩ := special_fiber_model s p ht
  have hc : Nat.card (A →ₐ[L] L) + 1 = finrank L A := by rw [hpts, hlen, h]
  have i := one_double_of_card_add_one hc
  have hindex : Nat.card (A →ₐ[L] L) - 1 = genericDegree K n m a - 2 := by
    rw [hpts, h, Nat.add_sub_add_right]
  rw [hindex] at i
  exact change_algebra e he i.some

/-- The number of distinct special planes never exceeds the generic degree. -/
theorem special_card_le_generic :
    Nat.card ↥(solutions (cellFrame (cellOver L x)) a m) ≤ genericDegree K n m a := by
  obtain ⟨A, _, _, _, hlen, hpts, _⟩ := special_fiber_model s p ht
  rw [← hpts, ← hlen]
  exact card_algHom_le_finrank L A L

/-- A reduced fiber has exactly the generic number of distinct points. -/
theorem reduced_iff_no_drop_all :
    AlgebraicGeometry.IsReduced (specialFiber K m a x) ↔
      genericDegree K n m a = Nat.card ↥(solutions (cellFrame (cellOver L x)) a m) := by
  have h := special_card_le_generic s p ht
  apply not_iff_not.mp
  exact (nonreduced_iff_drop_all s p ht).trans (by
    unfold genericDegree at h ⊢
    omega)

/-- The isomorphism to a disjoint union of reduced points applies in
every rank whenever the scheme fiber is reduced. -/
theorem fiber_iso_of_reduced (h : AlgebraicGeometry.IsReduced (specialFiber K m a x)) :
    let d := genericDegree K n m a
    ∃ e : specialFiber K m a x ≅ Spec ↧(Fin d → L),
      e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap L (Fin d → L))) =
        specialProjection K m a x :=
  fiber_iso_of_no_drop s p ht ((reduced_iff_no_drop_all s p ht).mp h)

end AllRanks

/-- In dimension or codimension at most three every nonreduced divisorial
fiber has one point of length two and all its other points are reduced. -/
theorem fiber_iso_of_nonreduced_min (s : Shape a n m)
    (p : ∃ H, Solution (geometricCell K ι n) a m H) (small : min k (n - k) ≤ 3)
    (ht : (aeval (R := K) x).ker.height = 1)
    (h : ¬ AlgebraicGeometry.IsReduced (specialFiber K m a x)) :
    let d := genericDegree K n m a
    ∃ e : specialFiber K m a x ≅ Spec ↧(DualNumber L × (Fin (d - 2) → L)),
      e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap L (DualNumber L × (Fin (d - 2) → L)))) =
        specialProjection K m a x := by
  have hd := (nonreduced_iff_drop_all s p ht).mp h
  exact fiber_iso_of_drop_one s p ht ((special_bound_min s p small ht).2.resolve_left
    (ne_of_gt hd))

theorem iso_over_common_model {X Y Z T : Scheme.{0}} {u : X ⟶ T} {v : Y ⟶ T}
    {w : Z ⟶ T} (h₁ : ∃ e : X ≅ Z, e.hom ≫ w = u) (h₂ : ∃ e : Y ≅ Z, e.hom ≫ w = v) :
    ∃ e : X ≅ Y, e.hom ≫ v = u := by
  obtain ⟨e, he⟩ := h₁
  obtain ⟨i, hi⟩ := h₂
  refine ⟨e ≪≫ i.symm, ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← hi, Iso.inv_hom_id_assoc, he]

/-- In any rank, a drop of at most one suffices for the two geometric
fibers to be isomorphic over the chosen field. The proof compares the
split algebras and makes no assertion about the labeling of reduced points. -/
theorem fiber_duality_of_bound (s : Shape a n m)
    (p : ∃ H, Solution (geometricCell K ι n) a m H)
    (ht : (aeval (R := K) x).ker.height = 1)
    (h : genericDegree K n m a ≤ Nat.card ↥(solutions (cellFrame (cellOver L x)) a m) + 1) :
    ∃ e : specialFiber K m a x ≅ specialFiber K k (fun i => transpose m (a i)) (dualPoint K x),
      e.hom ≫ specialProjection K k (fun i => transpose m (a i)) (dualPoint K x) =
        specialProjection K m a x := by
  have p' := (dual_positive K s.size s.rows s.bound).mp p
  have ht' := (dualPoint_height K x).trans ht
  have hg : genericDegree K n k (fun i => transpose m (a i)) = genericDegree K n m a :=
    (dual_degree K s.size s.rows s.bound).symm
  by_cases hr : AlgebraicGeometry.IsReduced (specialFiber K m a x)
  · have hr' := (not_iff_not.mp (dual_nonreduced_iff_all s p ht)).mp hr
    have i := fiber_iso_of_reduced (transpose_shape s) p' ht' hr'
    rw [hg] at i
    exact iso_over_common_model (fiber_iso_of_reduced s p ht hr) i
  · have hl : Nat.card ↥(solutions (cellFrame (cellOver L x)) a m) < genericDegree K n m a :=
      (nonreduced_iff_drop_all s p ht).mp hr
    have he := le_antisymm h (Nat.succ_le_of_lt hl)
    have he' : genericDegree K n k (fun i => transpose m (a i)) =
        Nat.card ↥(solutions (cellFrame (cellOver L (dualPoint K x)))
          (fun i => transpose m (a i)) k) + 1 := by
      rw [hg, he, Nat.card_congr (special_duality K x s.size s.rows s.bound)]
    have i := fiber_iso_of_drop_one (transpose_shape s) p' ht' he'
    rw [hg] at i
    exact iso_over_common_model (fiber_iso_of_drop_one s p ht he) i

/-- On corresponding divisorial flag tuples, the original and transposed
scheme fibers are isomorphic over `L` in dimension or codimension at most three. -/
theorem fiber_duality_min (s : Shape a n m)
    (p : ∃ H, Solution (geometricCell K ι n) a m H) (small : min k (n - k) ≤ 3)
    (ht : (aeval (R := K) x).ker.height = 1) :
    ∃ e : specialFiber K m a x ≅ specialFiber K k (fun i => transpose m (a i)) (dualPoint K x),
      e.hom ≫ specialProjection K k (fun i => transpose m (a i)) (dualPoint K x) =
        specialProjection K m a x := by
  apply fiber_duality_of_bound s p ht
  have h := (special_bound_min s p small ht).2
  unfold genericDegree
  omega

end ThreePlane.Duality
