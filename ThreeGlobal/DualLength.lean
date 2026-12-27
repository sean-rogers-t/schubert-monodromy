module

public import ThreeBridge.CensusExtension

/-!
# A deficit of one point determines the whole algebra

Choose a nonzero tangent, which must exist since the point count is less
than the dimension. Keep the first derivative at that point together with
the values at every point. Interpolation gives a surjective algebra map,
and the dimensions agree.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Duality

open ThreePlane.Cover ThreePlane.LocalLength Module

variable {L A : Type*} [Field L] [CommRing A] [Algebra L A] [Module.Finite L A]
    {π : A →ₐ[L] L} {d : A →ₗ[L] L}

/-- A parameter mapping to the infinitesimal unit under the jet map
and vanishing at all rational points. -/
private theorem exists_jet_parameter (hd : First π d) (hne : d ≠ 0) :
    ∃ z : A, (∀ τ : A →ₐ[L] L, τ z = 0) ∧ d z = 1 := by
  classical
  obtain ⟨t, ht, hdt⟩ := hd.normalized hne
  change π t = 0 at ht
  obtain ⟨e, he⟩ := evaluation_surjective (B := A) (L := L) (Pi.single π 1)
  have heπ : π e = 1 := (congrFun he π).trans (Pi.single_eq_same _ _)
  refine ⟨e * t, ?_, by rw [hd, heπ, hdt, ht, mul_zero, add_zero, one_mul]⟩
  intro τ
  by_cases h : τ = π
  · rw [h, map_mul, ht, mul_zero]
  have hτ : τ e = 0 := (congrFun he τ).trans (Pi.single_eq_of_ne h _)
  rw [map_mul, hτ, zero_mul]

/-- A first derivative at one point and all scalar values can be prescribed
independently. This does not require the ground field to be closed. -/
theorem jet_and_values_surjective (hd : First π d) (hne : d ≠ 0) :
    Function.Surjective (hd.jet.prod (AlgHom.pi fun τ : {τ : A →ₐ[L] L // τ ≠ π} => τ.val)) := by
  classical
  obtain ⟨z, hz, hdz⟩ := exists_jet_parameter hd hne
  rintro ⟨w, y⟩
  let f : (A →ₐ[L] L) → L := fun τ => if h : τ = π then w.fst else y ⟨τ, h⟩
  obtain ⟨x, hx⟩ := evaluation_surjective (B := A) (L := L) f
  let u := x + (w.snd - d x) • z
  have hu (τ : A →ₐ[L] L) : τ u = f τ := by
    unfold u
    rw [map_add, map_smul, hz, smul_zero, add_zero]
    exact congrFun hx τ
  refine ⟨u, Prod.ext (TrivSqZeroExt.ext ?_ ?_) ?_⟩
  · change π u = w.fst
    rw [hu, show f π = w.fst from dite_eq_left rfl]
  · change d u = w.snd
    unfold u
    rw [map_add, map_smul, hdz, smul_eq_mul, mul_one, add_sub_cancel]
  · funext τ
    change τ.val u = y τ
    rw [hu, show f τ.val = y τ from dite_eq_right τ.property]

/-- The decomposition indexed by all points except the chosen double point.
The first coordinate is its first-order jet. -/
theorem jet_and_values_bijective (hd : First π d) (hne : d ≠ 0)
    (h : Nat.card (A →ₐ[L] L) + 1 = finrank L A) :
    Function.Bijective (hd.jet.prod (AlgHom.pi fun τ : {τ : A →ₐ[L] L // τ ≠ π} => τ.val)) := by
  classical
  let := Fintype.ofFinite (A →ₐ[L] L)
  let f := hd.jet.prod (AlgHom.pi fun τ : {τ : A →ₐ[L] L // τ ≠ π} => τ.val)
  have hu : Function.Surjective f := jet_and_values_surjective hd hne
  have : Module.Finite L (DualNumber L) :=
    Module.finite_of_finrank_eq_succ (n := 1) (dualNumber_finrank L)
  have hr : finrank L A = finrank L (DualNumber L × ({τ : A →ₐ[L] L // τ ≠ π} → L)) := by
    have hpos : 0 < Fintype.card (A →ₐ[L] L) := Fintype.card_pos_iff.mpr ⟨π⟩
    rw [← h, Nat.card_eq_fintype_card, finrank_prod, dualNumber_finrank, finrank_pi,
      Fintype.card_subtype_compl (fun τ => τ = π), Fintype.card_subtype_eq]
    omega
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) hr).mpr hu,
    hu⟩

/-- The deficit forces at least one nonzero tangent. -/
private theorem exists_tangent_of_deficit [IsAlgClosed L]
    (h : Nat.card (A →ₐ[L] L) + 1 = finrank L A) :
    ∃ (π : A →ₐ[L] L) (d : A →ₗ[L] L), First π d ∧ d ≠ 0 := by
  by_contra! ha
  have he := ordinary_card_eq_finrank ha
  omega

/-- Over an algebraically closed field, a finite algebra with one fewer
point than its dimension is one dual-number factor times scalar factors.
The product of scalar factors may be empty. -/
theorem one_double_of_card_add_one [IsAlgClosed L]
    (h : Nat.card (A →ₐ[L] L) + 1 = finrank L A) :
    Nonempty (A ≃ₐ[L] (DualNumber L × (Fin (Nat.card (A →ₐ[L] L) - 1) → L))) := by
  classical
  obtain ⟨π, d, hd, hne⟩ := exists_tangent_of_deficit h
  let := Fintype.ofFinite (A →ₐ[L] L)
  have hc : Fintype.card {τ : A →ₐ[L] L // τ ≠ π} = Nat.card (A →ₐ[L] L) - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun τ => τ = π),
      Fintype.card_subtype_eq]
  let e := AlgEquiv.ofBijective _ (jet_and_values_bijective hd hne h)
  exact ⟨e.trans (AlgEquiv.prodCongr AlgEquiv.refl
    (AlgEquiv.piCongrLeft' L (fun _ => L) (Fintype.equivFinOfCardEq hc)))⟩

/-- With just one extra dimension, any nonzero tangent singles out the
double point. This tangent spans the tangent space and has no second-order
lift. Every other point has zero tangent space. -/
theorem unique_tangent_of_card_add_one (hd : First π d) (hne : d ≠ 0)
    (h : Nat.card (A →ₐ[L] L) + 1 = finrank L A) :
    Spans π d ∧ (¬ ∃ e, Second π d e) ∧
      ∀ σ : A →ₐ[L] L, σ ≠ π → ∀ f, First σ f → f = 0 := by
  classical
  obtain ⟨z, hz, hdz⟩ := exists_jet_parameter hd hne
  have ker (x : A) (hx : ∀ τ : A →ₐ[L] L, τ x = 0) : x = d x • z := by
    apply (jet_and_values_bijective hd hne h).injective
    refine Prod.ext (TrivSqZeroExt.ext ?_ ?_) ?_
    · change π x = π (d x • z)
      rw [map_smul, hz, smul_zero, hx]
    · change d x = d (d x • z)
      rw [map_smul, hdz, smul_eq_mul, mul_one]
    · funext τ
      change τ.val x = τ.val (d x • z)
      rw [map_smul, hz, smul_zero, hx]
  have coeff (σ : A →ₐ[L] L) (f : A →ₗ[L] L) (hf : First σ f) (x : A) :
      f x = (Pi.single σ 1 : (A →ₐ[L] L) → L) π * d x * f z := by
    obtain ⟨a, ha⟩ := evaluation_surjective (B := A) (L := L) (Pi.single σ 1)
    let e := a - d a • z
    have he (τ : A →ₐ[L] L) : τ e = (Pi.single σ 1 : (A →ₐ[L] L) → L) τ := by
      unfold e
      rw [map_sub, map_smul, hz, smul_zero, sub_zero]
      exact congrFun ha τ
    have hde : d e = 0 := by
      unfold e
      rw [map_sub, map_smul, hdz, smul_eq_mul, mul_one, sub_self]
    have hv (τ : A →ₐ[L] L) : τ (e * center σ x) = 0 := by
      rw [map_mul, he]
      by_cases hτ : τ = σ
      · rw [hτ, show σ (center σ x) = 0 from center_mem σ x, mul_zero]
      rw [Pi.single_eq_of_ne hτ, zero_mul]
    have hh := congrArg f (ker _ hv)
    have hdc : d (center σ x) = d x := by
      rw [center_apply, map_sub, Algebra.algebraMap_eq_smul_one, map_smul, hd.one, smul_zero,
        sub_zero]
    rw [hf, hf.center_eq, he, Pi.single_eq_same, one_mul, show σ (center σ x) = 0 from
      center_mem σ x, mul_zero, add_zero, map_smul, smul_eq_mul, hd, hde, zero_mul, add_zero,
      he, hdc] at hh
    exact hh
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    refine ⟨f z, LinearMap.ext fun x => ?_⟩
    rw [coeff π f hf, Pi.single_eq_same, one_mul, LinearMap.smul_apply, smul_eq_mul, mul_comm]
  · rintro ⟨e, he⟩
    have hzz := ker (z * z) (fun τ => by rw [map_mul, hz, zero_mul])
    rw [hd, hz, zero_mul, mul_zero, add_zero, zero_smul] at hzz
    have hsq := he.normalized_square (show z ∈ augIdeal π from hz π) hdz
    rw [hzz, map_zero] at hsq
    exact zero_ne_one hsq
  · intro σ hσ f hf
    apply LinearMap.ext
    intro x
    rw [coeff σ f hf, Pi.single_eq_of_ne hσ.symm, zero_mul, zero_mul]
    rfl

/-- Converse to the count from a single obstructed tangent direction. -/
theorem card_add_one_iff_one_double [IsAlgClosed L] :
    Nat.card (A →ₐ[L] L) + 1 = finrank L A ↔
      ∃ (π : A →ₐ[L] L) (d : A →ₗ[L] L), First π d ∧ d ≠ 0 ∧ Spans π d ∧
        (¬ ∃ e, Second π d e) ∧ ∀ σ : A →ₐ[L] L, σ ≠ π → ∀ f, First σ f → f = 0 := by
  constructor
  · intro h
    obtain ⟨π, d, hd, hne⟩ := exists_tangent_of_deficit h
    exact ⟨π, d, hd, hne, unique_tangent_of_card_add_one hd hne h⟩
  rintro ⟨π, d, hd, hne, hs, hno, ho⟩
  exact oneDouble_card_add_one_eq_finrank hd hne hs hno ho

/-- At the double point the actual localization is the dual numbers.
At every other point the localization is the ground field. -/
theorem local_algebras_of_card_add_one [IsAlgClosed L]
    (h : Nat.card (A →ₐ[L] L) + 1 = finrank L A) :
    ∃ π : A →ₐ[L] L,
      Nonempty (Localization.AtPrime (augIdeal π) ≃ₐ[L] DualNumber L) ∧
      ∀ σ : A →ₐ[L] L, σ ≠ π → Nonempty (Localization.AtPrime (augIdeal σ) ≃ₐ[L] L) := by
  obtain ⟨π, d, hd, hne, hs, hno, ho⟩ := card_add_one_iff_one_double.mp h
  exact ⟨π, ⟨localizedDualNumber _ (augIdeal_fg π) hd hne hs hno⟩,
    fun σ hσ => ⟨localizedBase _ (augIdeal_fg σ) (ho σ hσ)⟩⟩

end ThreePlane.Duality
