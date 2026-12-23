module

public import ThreeCover.HeightConverse
public import ThreePlane.Motion

/-!
# Height-one frame coordinates imply the divisorial hypothesis

The evaluation map records all entries of all input frames. An evaluation
kernel of height at most one suffices for the transcendence-degree bound.
The comparison is characteristic free. Subsequent use of derivations in
the framed incidence theorem imposes the characteristic-zero hypothesis.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Frame

open Module Cover MvPolynomial

variable {K L b ι : Type*} [Field K] [Field L] [Algebra K L]
    [Finite b] [Finite ι] {g : ι → Frame L b}

/-- There is one input coordinate for every ordered triple of indices. -/
theorem finrank_flag_coordinates (L ι b : Type*) [Field L] [Finite ι] [Finite b] :
    finrank L (ι → End L (b → L)) = Nat.card (ι × b × b) := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite b
  change finrank L (ι → ((b → L) →ₗ[L] (b → L))) = _
  rw [finrank_pi_fintype]
  simp [finrank_linearMap, Nat.card_eq_fintype_card]

/-- Pure cardinal formulation of the coordinate dimension bound. -/
theorem divisorial_iff_trdeg_cardinal :
    Divisorial K g ↔
      (Nat.card (ι × b × b) : Cardinal) ≤
        Algebra.trdeg K (IntermediateField.adjoin K (Set.range (flagEntries g))) + 1 := by
  have ht := entries_trdeg_finite K (flagEntries g)
  unfold Divisorial
  rw [finrank_flag_coordinates]
  conv_rhs => rw [← Cardinal.cast_toNat_of_lt_aleph0 ht]
  rw [← Nat.cast_succ, Nat.cast_le]

/-- An algebraically independent selection containing all but at most one
of the entries also suffices. -/
theorem divisorial_of_independent_selection {I : Type*} (u : I → ι × b × b)
    (hc : Nat.card (ι × b × b) ≤ Nat.card I + 1)
    (hi : AlgebraicIndependent K (flagEntries g ∘ u)) : Divisorial K g := by
  unfold Divisorial
  rw [finrank_flag_coordinates]
  exact hc.trans (Nat.add_le_add_right (entries_trdeg_lower_bound u hi) 1)

/-- Equivalently there is an algebraically independent selection of all
but at most one entry. This covers a zero-dimensional coordinate space. -/
theorem divisorial_iff_independent_selection :
    Divisorial K g ↔ ∃ u : Fin (Nat.card (ι × b × b) - 1) → ι × b × b,
      AlgebraicIndependent K (flagEntries g ∘ u) := by
  constructor
  · intro h
    unfold Divisorial at h
    rw [finrank_flag_coordinates] at h
    obtain ⟨u, hu⟩ := entries_independent_selection K (flagEntries g)
    have hle : Nat.card (ι × b × b) - 1 ≤
        (Algebra.trdeg K (IntermediateField.adjoin K (Set.range (flagEntries g)))).toNat := by
      omega
    exact ⟨u ∘ Fin.castLE hle, hu.comp _ (Fin.castLE_injective hle)⟩
  · rintro ⟨u, hu⟩
    apply divisorial_of_independent_selection u _ hu
    rw [Nat.card_fin]
    omega

/-- A single polynomial generates all relations among the frame entries.
The zero polynomial is allowed. -/
theorem divisorial_of_ker_eq_span_singleton {P : MvPolynomial (ι × b × b) K}
    (h : (aeval (R := K) (flagEntries g)).ker = Ideal.span {P}) : Divisorial K g := by
  unfold Divisorial
  rw [finrank_flag_coordinates]
  exact entries_trdeg_bound_of_principal (K := K) (x := flagEntries g) ⟨P, h⟩

theorem divisorial_of_ker_isPrincipal
    (h : (aeval (R := K) (flagEntries g)).ker.IsPrincipal) : Divisorial K g := by
  obtain ⟨P, hp⟩ := h
  exact divisorial_of_ker_eq_span_singleton hp

/-- The defect condition characterizes principality of the full relation ideal. -/
theorem divisorial_iff_ker_isPrincipal :
    Divisorial K g ↔ (aeval (R := K) (flagEntries g)).ker.IsPrincipal := by
  refine ⟨fun h ↦ ?_, divisorial_of_ker_isPrincipal⟩
  unfold Divisorial at h
  rw [finrank_flag_coordinates] at h
  exact entryIdeal_principal_of_trdeg_bound h

/-- The defect condition is equivalent to the geometric height bound. -/
theorem divisorial_iff_height_le_one :
    Divisorial K g ↔ (aeval (R := K) (flagEntries g)).ker.height ≤ 1 := by
  unfold Divisorial
  rw [finrank_flag_coordinates]
  exact entryIdeal_height_le_one_iff.symm

/-- This covers both the generic point of the input space and the
generic point of any one of its prime divisors. -/
theorem divisorial_of_height_le_one
    (h : (aeval (R := K) (flagEntries g)).ker.height ≤ 1) : Divisorial K g := by
  unfold Divisorial
  rw [finrank_flag_coordinates]
  exact entries_trdeg_bound_of_height_le_one h

theorem divisorial_of_height_one
    (h : (aeval (R := K) (flagEntries g)).ker.height = 1) : Divisorial K g :=
  divisorial_of_height_le_one h.le

/-- A faithful specialization of the coordinate quotient at a prime of
height at most one suffices. One may further enlarge the ambient field. -/
theorem divisorial_of_quotient_embedding {Q : Ideal (MvPolynomial (ι × b × b) K)}
    (hQ : Q.height ≤ 1) (f : (MvPolynomial (ι × b × b) K ⧸ Q) →ₐ[K] L)
    (hf : Function.Injective f)
    (hc : ∀ j, f (Ideal.Quotient.mkₐ K Q (X j)) = flagEntries g j) :
    Divisorial K g := by
  apply divisorial_of_height_le_one
  change (entryIdeal K (flagEntries g)).height ≤ 1
  rw [entryIdeal_eq_of_quotient_embedding f hf hc]
  exact hQ

/-- Equality in the bound distinguishes the height-one case. -/
theorem flag_height_one_iff_trdeg_eq :
    (aeval (R := K) (flagEntries g)).ker.height = 1 ↔
      finrank L (ι → End L (b → L)) =
        (Algebra.trdeg K (IntermediateField.adjoin K (Set.range (flagEntries g)))).toNat + 1 := by
  rw [finrank_flag_coordinates]
  exact entryIdeal_height_eq_one_iff

/-- Height one gives equality in the defining bound. -/
theorem flag_trdeg_eq_of_height_one
    (h : (aeval (R := K) (flagEntries g)).ker.height = 1) :
    finrank L (ι → End L (b → L)) =
      (Algebra.trdeg K (IntermediateField.adjoin K (Set.range (flagEntries g)))).toNat + 1 :=
  flag_height_one_iff_trdeg_eq.mp h

/-- In characteristic zero, the full field of parameters admits exactly
one fewer independent coordinate velocity at a height-one point. -/
theorem flag_parameter_rank_of_height_one [CharZero K]
    (h : (aeval (R := K) (flagEntries g)).ker.height = 1) :
    finrank L (parameterMap K (flagEntries g)).range + 1 =
      finrank L (ι → End L (b → L)) := by
  rw [parameterMap_finrank, flag_trdeg_eq_of_height_one h]

end ThreePlane.Frame
