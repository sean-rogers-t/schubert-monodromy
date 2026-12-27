module

public import ThreeGlobal.DualLength

/-!
# Finite algebras with simple and double points

A nonzero tangent induces a surjective map of the local ring onto the
dual numbers. When the local length is two, its injectivity forces all
tangents to be proportional and obstructs second-order lifts. Conversely,
these conditions identify the local ring with the dual numbers.

Over an algebraically closed field, applying the tangent test at every
point gives a product decomposition and determines both factor counts.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Moving

open ThreePlane.LocalLength ThreePlane.Cover Module
variable {L A : Type*} [Field L] [CommRing A] [Algebra L A]

section Local

variable {π : A →ₐ[L] L} {d : A →ₗ[L] L}

/-- A nonzero tangent realizes the dual numbers as a quotient of the local ring. -/
private theorem local_jet_surjective (hd : First π d) (hne : d ≠ 0) :
    ∃ g : Localization.AtPrime (augIdeal π) →ₐ[L] DualNumber L,
      Function.Surjective g ∧ ∀ x : A, g (algebraMap A _ x) = hd.jet x := by
  have hu (s : (augIdeal π).primeCompl) : IsUnit (hd.jet s) :=
    TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr s.property)
  let g : Localization.AtPrime (augIdeal π) →ₐ[L] DualNumber L := IsLocalization.liftAlgHom hu
  have hg (x : A) : g (algebraMap A _ x) = hd.jet x :=
    IsLocalization.lift_eq (S := Localization.AtPrime (augIdeal π)) (g := hd.jet.toRingHom) hu x
  refine ⟨g, ?_, hg⟩
  intro w
  obtain ⟨x, hx⟩ := (show Function.Surjective hd.jet from hd.surjective hne) w
  exact ⟨_, (hg x).trans hx⟩

/-- If the local ring has length two, every nonzero tangent spans and
has no second-order lift. -/
theorem tangent_of_local_two (hd : First π d) (hne : d ≠ 0)
    (h : finrank L (Localization.AtPrime (augIdeal π)) = 2) :
    Spans π d ∧ ¬ ∃ e, Second π d e := by
  let B := Localization.AtPrime (augIdeal π)
  have : Module.Finite L B := Module.finite_of_finrank_eq_succ (n := 1) h
  have : Module.Finite L (DualNumber L) :=
    Module.finite_of_finrank_eq_succ (n := 1) (dualNumber_finrank L)
  obtain ⟨g, hsur, hg⟩ := local_jet_surjective hd hne
  have hij : Function.Injective g :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := g.toLinearMap)
      (h.trans (dualNumber_finrank L).symm)).mpr hsur
  have hz (x : A) (hx : π x = 0) (hdx : d x = 0) :
      ∃ s ∉ augIdeal π, s * x = 0 := by
    have h : algebraMap A B x = 0 := hij (by
      rw [hg, map_zero]
      exact TrivSqZeroExt.ext hx hdx)
    obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff (augIdeal π).primeCompl B x).mp h
    exact ⟨s.val, s.property, hs⟩
  obtain ⟨t, ht, hdt⟩ := hd.normalized hne
  change π t = 0 at ht
  constructor
  · intro f hf
    refine ⟨f t, LinearMap.ext fun x => ?_⟩
    let y := center π x - d x • t
    have hy : π y = 0 := by
      unfold y
      rw [map_sub, map_smul, show π (center π x) = 0 from center_mem π x, ht, smul_zero, sub_zero]
    have hdy : d y = 0 := by
      unfold y
      rw [map_sub, hd.center_eq, map_smul, hdt, smul_eq_mul, mul_one, sub_self]
    obtain ⟨s, hs, hkill⟩ := hz y hy hdy
    have hf' := hf s y
    rw [hkill, map_zero, hy, mul_zero, add_zero] at hf'
    have hfy : f y = 0 := (mul_eq_zero.mp hf'.symm).resolve_left hs
    unfold y at hfy
    rw [map_sub, hf.center_eq, map_smul, sub_eq_zero, smul_eq_mul] at hfy
    rw [hfy, LinearMap.smul_apply, smul_eq_mul, mul_comm]
  · rintro ⟨e, he⟩
    have hy : π (t * t) = 0 := by rw [map_mul, ht, zero_mul]
    have hdy : d (t * t) = 0 := by rw [hd, ht, zero_mul, mul_zero, add_zero]
    obtain ⟨s, hs, hkill⟩ := hz (t * t) hy hdy
    have he' := he s (t * t)
    rw [hkill, map_zero, he.normalized_square (show t ∈ augIdeal π from ht) hdt, hy, hdy,
      mul_zero, mul_zero, add_zero, add_zero, mul_one] at he'
    exact hs he'.symm

variable [Algebra.FiniteType L A]

/-- Local length one is equivalent to the vanishing of every tangent. -/
theorem local_one_iff (π : A →ₐ[L] L) :
    finrank L (Localization.AtPrime (augIdeal π)) = 1 ↔
      ∀ d : A →ₗ[L] L, First π d → d = 0 := by
  refine ⟨?_, atPrime_finrank_eq_one⟩
  intro h d hd
  by_contra hne
  have : Module.Finite L (Localization.AtPrime (augIdeal π)) :=
    Module.finite_of_finrank_eq_succ (n := 0) h
  obtain ⟨g, hsur, -⟩ := local_jet_surjective hd hne
  have hl := LinearMap.finrank_le_finrank_of_surjective (f := g.toLinearMap) hsur
  rw [dualNumber_finrank, h] at hl
  omega

/-- Local length two is equivalent to a single nonzero tangent direction
without any second-order lift. -/
theorem local_two_iff (π : A →ₐ[L] L) :
    finrank L (Localization.AtPrime (augIdeal π)) = 2 ↔
      ∃ d : A →ₗ[L] L, First π d ∧ d ≠ 0 ∧ Spans π d ∧ ¬ ∃ e, Second π d e := by
  constructor
  · intro h
    have ht : ∃ d : A →ₗ[L] L, First π d ∧ d ≠ 0 := by
      by_contra! h0
      have := atPrime_finrank_eq_one h0
      omega
    obtain ⟨d, hd, hne⟩ := ht
    exact ⟨d, hd, hne, tangent_of_local_two hd hne h⟩
  rintro ⟨d, hd, hne, hs, hno⟩
  exact atPrime_finrank_eq_two hd hne hs hno

/-- Testing all nonzero tangents at a point detects exactly the local rings
of length one or two. -/
theorem local_simple_iff (π : A →ₐ[L] L) :
    (finrank L (Localization.AtPrime (augIdeal π)) = 1 ∨
      finrank L (Localization.AtPrime (augIdeal π)) = 2) ↔
      ∀ d : A →ₗ[L] L, First π d → d ≠ 0 → Spans π d ∧ ¬ ∃ e, Second π d e := by
  constructor
  · rintro (h | h) d hd hne
    · exact (hne ((local_one_iff π).mp h d hd)).elim
    exact tangent_of_local_two hd hne h
  intro h
  by_cases ht : ∃ d : A →ₗ[L] L, First π d ∧ d ≠ 0
  · obtain ⟨d, hd, hne⟩ := ht
    exact Or.inr ((local_two_iff π).mpr ⟨d, hd, hne, h d hd hne⟩)
  exact Or.inl ((local_one_iff π).mpr fun d hd => by_contra fun hne => ht ⟨d, hd, hne⟩)

end Local

section Global

/-- A rational point admitting a nonzero tangent. -/
def TangentPoint (π : A →ₐ[L] L) : Prop :=
  ∃ d : A →ₗ[L] L, First π d ∧ d ≠ 0

private def splitPi {I : Type*} (P : I → Type*) [∀ i, CommRing (P i)]
    [∀ i, Algebra L (P i)] (q : I → Prop) [DecidablePred q] :
    ((i : I) → P i) ≃ₐ[L] (((i : {i // q i}) → P i.val) × ((i : {i // ¬ q i}) → P i.val)) where
  toEquiv := Equiv.piEquivPiSubtypeProd q P
  map_add' := fun _ _ => rfl
  map_mul' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

variable [Module.Finite L A] [IsAlgClosed L]

/-- The dual-number factors are indexed by precisely the points with
nonzero tangent space, and all remaining factors are copies of the field. -/
theorem indexed_simple_algebra
    (h : ∀ (π : A →ₐ[L] L) (d : A →ₗ[L] L), First π d → d ≠ 0 →
      Spans π d ∧ ¬ ∃ e, Second π d e) :
    Nonempty (A ≃ₐ[L] (({π : A →ₐ[L] L // TangentPoint π} → DualNumber L) ×
      ({π : A →ₐ[L] L // ¬ TangentPoint π} → L))) := by
  classical
  have h0 (π : A →ₐ[L] L) (hp : ¬ TangentPoint π) (d : A →ₗ[L] L) (hd : First π d) : d = 0 :=
    by_contra fun hn => hp ⟨d, hd, hn⟩
  have hin : Function.Injective (neighborhoodMap L A) := by
    apply neighborhoodMap_injective
    intro π
    by_cases hp : TangentPoint π
    · obtain ⟨d, hd, hne⟩ := hp
      obtain ⟨hs, ho⟩ := h π d hd hne
      exact exists_annihilator_of_no_second (augIdeal_fg π) hd hne hs ho
    obtain ⟨s, hs, hk⟩ := exists_annihilator_of_no_first (augIdeal_fg π) (h0 π hp)
    exact ⟨s, hs, fun x hx => hk x (Ideal.pow_le_self (by decide : 2 ≠ 0) hx)⟩
  let e := AlgEquiv.ofBijective (neighborhoodMap L A) ⟨hin, neighborhoodMap_surjective⟩
  have h1 (p : {π : A →ₐ[L] L // TangentPoint π}) :
      Nonempty (firstNeighborhood p.val ≃ₐ[L] DualNumber L) := by
    obtain ⟨d, hd, hne⟩ := p.property
    exact ⟨doubleNeighborhood hd hne (h p.val d hd hne).1⟩
  let b := AlgEquiv.piCongrRight fun p => Classical.choice (h1 p)
  let c := AlgEquiv.piCongrRight fun p : {π : A →ₐ[L] L // ¬ TangentPoint π} =>
    ordinaryNeighborhood (h0 p.val p.property)
  exact ⟨(e.trans (splitPi firstNeighborhood TangentPoint)).trans (AlgEquiv.prodCongr b c)⟩

/-- The excess dimension counts the points with nonzero tangent space.
Each contributes one additional dimension. -/
theorem simple_counts
    (h : ∀ (π : A →ₐ[L] L) (d : A →ₗ[L] L), First π d → d ≠ 0 →
      Spans π d ∧ ¬ ∃ e, Second π d e) :
    finrank L A ≤ 2 * Nat.card (A →ₐ[L] L) ∧
      Nat.card {π : A →ₐ[L] L // TangentPoint π} = finrank L A - Nat.card (A →ₐ[L] L) ∧
      Nat.card {π : A →ₐ[L] L // ¬ TangentPoint π} = 2 * Nat.card (A →ₐ[L] L) - finrank L A := by
  classical
  let := Fintype.ofFinite (A →ₐ[L] L)
  obtain ⟨e⟩ := indexed_simple_algebra h
  have : Module.Finite L (DualNumber L) :=
    Module.finite_of_finrank_eq_succ (n := 1) (dualNumber_finrank L)
  have hr := e.toLinearEquiv.finrank_eq
  rw [finrank_prod, finrank_pi, finrank_pi_fintype] at hr
  simp only [dualNumber_finrank, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hr
  have hc := Fintype.card_subtype_compl (fun π : A →ₐ[L] L => TangentPoint π)
  have hl := Fintype.card_subtype_le (fun π : A →ₐ[L] L => TangentPoint π)
  simp only [Nat.card_eq_fintype_card]
  omega

/-- The excess dimension counts the double points. The product formula
also covers an empty set of either kind of point. -/
theorem simple_algebra
    (h : ∀ (π : A →ₐ[L] L) (d : A →ₗ[L] L), First π d → d ≠ 0 →
      Spans π d ∧ ¬ ∃ e, Second π d e) :
    finrank L A ≤ 2 * Nat.card (A →ₐ[L] L) ∧
      Nonempty (A ≃ₐ[L] ((Fin (finrank L A - Nat.card (A →ₐ[L] L)) → DualNumber L) ×
        (Fin (2 * Nat.card (A →ₐ[L] L) - finrank L A) → L))) := by
  classical
  let := Fintype.ofFinite (A →ₐ[L] L)
  obtain ⟨e⟩ := indexed_simple_algebra h
  obtain ⟨hl, hd, ho⟩ := simple_counts h
  rw [Nat.card_eq_fintype_card (α := {π : A →ₐ[L] L // TangentPoint π})] at hd
  rw [Nat.card_eq_fintype_card (α := {π : A →ₐ[L] L // ¬ TangentPoint π})] at ho
  exact ⟨hl, ⟨e.trans (AlgEquiv.prodCongr
    (AlgEquiv.piCongrLeft' L (fun _ => DualNumber L) (Fintype.equivFinOfCardEq hd))
    (AlgEquiv.piCongrLeft' L (fun _ => L) (Fintype.equivFinOfCardEq ho)))⟩⟩

end Global

end ThreePlane.Moving
