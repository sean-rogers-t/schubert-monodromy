module

public import ThreePlane.LocalTruncate

/-!
# Finiteness of isolated rational points

A Noetherian algebra has only finitely many rational points admitting
elements that separate them from all other rational points. In particular,
a finite-type algebra has only finitely many points with vanishing tangent.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.LocalLength

variable {F A : Type*} [Field F] [CommRing A] [Algebra F A]

/-- A Noetherian algebra admits only finitely many points in a set if
each of them can be singled out by a function on that set. -/
theorem finite_of_separators [IsNoetherianRing A] {S : Set (A →ₐ[F] F)}
    (h : ∀ π ∈ S, ∃ s : A, π s ≠ 0 ∧ ∀ τ ∈ S, τ ≠ π → τ s = 0) : S.Finite := by
  classical
  choose s hs hz using fun π : S => h π π.property
  have hi : Function.Injective s := by
    intro π τ heq
    by_contra hne
    exact hs π (heq.symm ▸ hz τ π π.property (fun he => hne (Subtype.ext he)))
  obtain ⟨T, hT, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := A)
    (Set.range s)).mp (IsNoetherian.noetherian _)
  apply Set.finite_coe_iff.mp
  apply (Set.finite_range_iff hi).mp
  refine T.finite_toSet.subset ?_
  rintro _ ⟨π, rfl⟩
  by_contra hmiss
  have hle : Submodule.span A (Set.range s) ≤ augIdeal π.val := by
    rw [hspan]
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨τ, rfl⟩ := hT hx
    exact hz τ π π.property (fun he => hmiss ((Subtype.ext he : π = τ).symm ▸ hx))
  exact hs π (hle (Submodule.subset_span (Set.mem_range_self π)))

/-- A single denominator killing the square of the augmentation ideal
separates the augmented point from every other rational point. -/
theorem separates_of_annihilates_square {π τ : A →ₐ[F] F} {s : A}
    (h : ∀ x ∈ augIdeal π ^ 2, s * x = 0) (hne : τ ≠ π) : τ s = 0 := by
  by_contra hs
  apply hne
  apply AlgHom.ext
  intro x
  have hz := congrArg τ (h (center π x * center π x) (by
    rw [pow_two (augIdeal π)]
    exact Ideal.mul_mem_mul (center_mem π x) (center_mem π x)))
  rw [map_mul, map_mul, map_zero] at hz
  have hc : τ (center π x) = 0 := mul_self_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hs)
  rw [center_apply, map_sub, τ.commutes, sub_eq_zero] at hc
  exact hc

/-- This includes ordinary reduced points and obstructed double points. -/
theorem finite_annihilator_square [IsNoetherianRing A] :
    {π : A →ₐ[F] F | ∃ s ∉ augIdeal π, ∀ x ∈ augIdeal π ^ 2, s * x = 0}.Finite := by
  apply finite_of_separators
  rintro π ⟨s, hs, hk⟩
  exact ⟨s, hs, fun _ _ hne => separates_of_annihilates_square hk hne⟩

variable [Algebra.FiniteType F A]

/-- The set of rational points of a finite-type algebra having zero
tangent space is finite. The algebra can also have positive-dimensional
components. -/
theorem finite_no_first :
    {π : A →ₐ[F] F | ∀ f : A →ₗ[F] F, First π f → f = 0}.Finite := by
  have := Algebra.FiniteType.isNoetherianRing F A
  apply (finite_annihilator_square (F := F) (A := A)).subset
  intro π hπ
  obtain ⟨s, hs, hk⟩ := exists_annihilator_of_no_first (augIdeal_fg π) hπ
  exact ⟨s, hs, fun x hx => hk x (Ideal.pow_le_self (by decide : 2 ≠ 0) hx)⟩

/-- The same finiteness holds for the points with a unique tangent
direction obstructed at second order. -/
theorem finite_obstructed :
    {π : A →ₐ[F] F | ∃ d : A →ₗ[F] F, First π d ∧ d ≠ 0 ∧ Spans π d ∧
      ¬ ∃ e : A →ₗ[F] F, Second π d e}.Finite := by
  have := Algebra.FiniteType.isNoetherianRing F A
  apply (finite_annihilator_square (F := F) (A := A)).subset
  rintro π ⟨d, hd, hne, hs, hno⟩
  exact exists_annihilator_of_no_second (augIdeal_fg π) hd hne hs hno

/-- One designated point can be omitted from the tangent calculation. -/
theorem finite_no_first_except {S : Set (A →ₐ[F] F)} (π₀ : A →ₐ[F] F)
    (h : ∀ π ∈ S, π ≠ π₀ → ∀ f : A →ₗ[F] F, First π f → f = 0) : S.Finite := by
  refine ((finite_no_first (F := F) (A := A)).insert π₀).subset ?_
  intro π hπ
  exact Set.mem_insert_iff.mpr (or_iff_not_imp_left.mpr (h π hπ))

end ThreePlane.LocalLength
