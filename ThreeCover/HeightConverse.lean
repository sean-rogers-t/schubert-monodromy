module

public import ThreeCover.HeightEntries

/-!
# The converse to the height-one bound

A strict chain of two nonzero prime relations would cost at least two
transcendence degrees. This proves that the numerical condition is
equivalent to the height bound on the full kernel of evaluation.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Cover

open MvPolynomial

variable {K L I J : Type*} [Field K] [Field L] [Algebra K L]

/-- An independent family in the target lifts to an independent family
in the source, even after adjoining a nonzero element of the kernel. -/
theorem independent_insert_kernel {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [Algebra K R] [Algebra K S] (f : R →ₐ[K] S) {y : I → R}
    (hy : AlgebraicIndependent K (f ∘ y)) {a : R} (ha : a ≠ 0) (hf : f a = 0) :
    AlgebraicIndependent K (fun o : Option I ↦ o.elim a y) := by
  have hi : AlgebraicIndependent K y := AlgebraicIndependent.of_comp f hy
  apply (hi.option_iff_transcendental a).mpr
  intro halg
  obtain ⟨u, hne, v, hv⟩ := halg.exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero ha)
  have hz : f u = 0 := by
    change f (algebraMap (Algebra.adjoin K (Set.range y)) R u) = 0
    rw [hv, map_mul, hf, zero_mul]
  have he : aeval (f ∘ y) (hi.repr u) = 0 := by
    change aeval (fun i ↦ f (y i)) (hi.repr u) = 0
    rw [← comp_aeval y f, AlgHom.comp_apply, hi.aeval_repr, hz]
  have hu := algebraicIndependent_iff.mp hy _ he
  have hv' := hi.aeval_repr u
  rw [hu, map_zero] at hv'
  exact hne ((Algebra.adjoin K (Set.range y)).coe_eq_zero.mp hv'.symm)

variable [Finite J]

variable (K) in
/-- A transcendence basis can be selected from the entries themselves. -/
theorem entries_independent_selection (x : J → L) :
    ∃ u : Fin (Algebra.trdeg K (IntermediateField.adjoin K (Set.range x))).toNat → J,
      AlgebraicIndependent K (x ∘ u) := by
  let E := IntermediateField.adjoin K (Set.range x)
  let _ := fieldEntries_algebraic K x
  obtain ⟨s, hs, hb⟩ := exists_isTranscendenceBasis_subset (R := K) (Set.range (fieldEntries K x))
  let _ : Fintype s := ((Set.finite_range _).subset hs).fintype
  have hc : Fintype.card s = (Algebra.trdeg K E).toNat := by
    rw [← hb.cardinalMk_eq_trdeg, Cardinal.mk_fintype, Cardinal.toNat_natCast]
  let e := (Fintype.equivFinOfCardEq hc).symm
  obtain ⟨u, hu⟩ := Classical.axiomOfChoice fun i ↦ hs (e i).property
  have hi := (hb.1.map' (f := E.val) Subtype.val_injective).comp e e.injective
  have he : x ∘ u = (E.val ∘ (Subtype.val : s → E)) ∘ e := by
    funext i
    exact congrArg Subtype.val (hu i)
  exact ⟨u, he.symm ▸ hi⟩

variable {x : J → L}

/-- A nonzero prime strictly below the entry ideal accounts for two extra
independent polynomials above the chosen coordinate transcendence basis. -/
theorem trdeg_add_two_le_of_intermediate_prime {p : Ideal (MvPolynomial J K)}
    [p.IsPrime] (hp : p ≠ ⊥) (hlt : p < entryIdeal K x) :
    (Algebra.trdeg K (IntermediateField.adjoin K (Set.range x))).toNat + 2 ≤ Nat.card J := by
  let d := (Algebra.trdeg K (IntermediateField.adjoin K (Set.range x))).toNat
  obtain ⟨u, hu⟩ := entries_independent_selection K x
  let y : Fin d → MvPolynomial J K := fun i ↦ X (u i)
  let f := Ideal.Quotient.mkₐ K p
  let g := Ideal.Quotient.liftₐ p (aeval (R := K) x) (fun _ hy ↦ hlt.le hy)
  obtain ⟨P, hP, hn⟩ := p.ne_bot_iff.mp hp
  obtain ⟨Q, hQ, hne⟩ := Set.not_subset.mp hlt.not_ge
  have hP' : f P = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hP
  have hQ' : f Q ≠ 0 := fun h ↦ hne (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hQ0 : g (f Q) = 0 := hQ
  have hi : AlgebraicIndependent K (g ∘ (f ∘ y)) := by
    have he : g ∘ (f ∘ y) = x ∘ u := funext fun i ↦ aeval_X x (u i)
    rw [he]
    exact hu
  have h1 := independent_insert_kernel g hi hQ' hQ0
  let z := fun o : Option (Fin d) ↦ o.elim Q y
  have h2 : AlgebraicIndependent K (f ∘ z) := by
    have he : f ∘ z = fun o : Option (Fin d) ↦ o.elim (f Q) (f ∘ y) := by
      funext i
      cases i <;> rfl
    rwa [he]
  have h3 := (independent_insert_kernel f h2 hn hP').lift_cardinalMk_le_trdeg
  rw [trdeg_of_isDomain] at h3
  have h4 := Cardinal.toNat_le_toNat h3
    (Cardinal.lift_lt_aleph0.mpr (Cardinal.lift_lt_aleph0.mpr (Cardinal.mk_lt_aleph0 J)))
  rw [Cardinal.toNat_lift, Cardinal.toNat_lift, Cardinal.toNat_lift,
    Cardinal.mk_fintype, Cardinal.toNat_natCast, Cardinal.toNat_mk,
    Fintype.card_option, Fintype.card_option, Fintype.card_fin] at h4
  exact h4

/-- If the transcendence defect is at most one, the evaluation kernel
is principal. This includes an identically zero kernel. -/
theorem entryIdeal_principal_of_trdeg_bound
    (h : Nat.card J ≤ (Algebra.trdeg K (IntermediateField.adjoin K (Set.range x))).toNat + 1) :
    (entryIdeal K x).IsPrincipal := by
  by_cases hz : entryIdeal K x = ⊥
  · exact ⟨0, hz.trans (Ideal.span_singleton_eq_bot.mpr rfl).symm⟩
  have hi : (entryIdeal K x).IsPrime := RingHom.ker_isPrime _
  obtain ⟨P, hp, hP⟩ := hi.exists_mem_prime_of_ne_bot hz
  have hle := (Ideal.span_singleton_le_iff_mem _).mpr hp
  refine ⟨P, (le_antisymm hle ?_).symm⟩
  by_contra hn
  have : (Ideal.span {P}).IsPrime := (Ideal.span_singleton_prime hP.ne_zero).mpr hP
  have h2 := trdeg_add_two_le_of_intermediate_prime
    (mt Ideal.span_singleton_eq_bot.mp hP.ne_zero) (lt_of_le_not_ge hle hn)
  omega

/-- The height bound on a polynomial kernel is precisely the defect bound. -/
theorem entryIdeal_height_le_one_iff :
    (entryIdeal K x).height ≤ 1 ↔
      Nat.card J ≤ (Algebra.trdeg K (IntermediateField.adjoin K (Set.range x))).toNat + 1 := by
  refine ⟨entries_trdeg_bound_of_height_le_one, fun h ↦ ?_⟩
  obtain ⟨P, hp⟩ := entryIdeal_principal_of_trdeg_bound h
  have hi : (entryIdeal K x).IsPrime := RingHom.ker_isPrime _
  change entryIdeal K x = Ideal.span {P} at hp
  rw [hp]
  exact Ideal.height_span_singleton_le_one (fun hu ↦
    hi.ne_top (hp.trans (Ideal.span_singleton_eq_top.mpr hu)))

/-- A genuine height-one prime corresponds to exactly one missing
transcendence degree. -/
theorem entryIdeal_height_eq_one_iff :
    (entryIdeal K x).height = 1 ↔
      Nat.card J = (Algebra.trdeg K (IntermediateField.adjoin K (Set.range x))).toNat + 1 := by
  constructor
  · intro h
    obtain ⟨P, hp⟩ := entryIdeal_principal_of_height_le_one h.le
    apply entries_trdeg_eq_of_nonzero_generator hp
    intro he
    exact Ideal.ne_bot_of_height_eq_one h (hp.trans (Ideal.span_singleton_eq_bot.mpr he))
  · intro h
    apply le_antisymm (entryIdeal_height_le_one_iff.mpr h.le)
    apply Order.one_le_iff_ne_zero.mpr
    intro hz
    have hi : AlgebraicIndependent K x :=
      algebraicIndependent_iff_ker_eq_bot.mpr (Ideal.height_eq_zero_iff_eq_bot.mp hz)
    have hle := entries_trdeg_lower_bound (x := x) id hi
    omega

omit [Finite J] in
/-- A faithful field specialization of a coordinate quotient has exactly
the defining ideal as the kernel of evaluation of its coordinate tuple. -/
theorem entryIdeal_eq_of_quotient_embedding {Q : Ideal (MvPolynomial J K)}
    (f : (MvPolynomial J K ⧸ Q) →ₐ[K] L) (hf : Function.Injective f)
    (hc : ∀ j, f (Ideal.Quotient.mkₐ K Q (X j)) = x j) : entryIdeal K x = Q := by
  have he : aeval (R := K) x = f.comp (Ideal.Quotient.mkₐ K Q) := by
    apply MvPolynomial.algHom_ext
    intro j
    exact (aeval_X x j).trans (hc j).symm
  ext P
  change aeval (R := K) x P = 0 ↔ P ∈ Q
  rw [he, AlgHom.comp_apply, ← map_zero f, hf.eq_iff, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem]

end ThreePlane.Cover
