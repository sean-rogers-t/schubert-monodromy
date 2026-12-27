module

public import ThreeGlobal.ExchangeOrientationProjective
import all ThreeGlobal.RankObstructionSpecial

/-!
# Common zeros of the coefficients of a mixed prime

A tuple whose derivative velocities are missing at most one direction
cannot annihilate the whole coefficient vector. Otherwise a generator
of its principal relation ideal divides both the prime and an opposite
partial derivative.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.CutField

open ThreePlane.Cover MvPolynomial

variable {K L I J T : Type} [Field K] [Field L] [Algebra K L] {x w : I → L}

private theorem principal_of_derivatives [Finite I] [CharZero K]
    (hd : ∀ v : I → L, ∃ (D : Derivation K L L) (t : L), ∀ i, D (x i) + t * w i = v i) :
    (entryIdeal K x).IsPrincipal := by
  apply entryIdeal_principal_of_trdeg_bound
  by_cases hi : AlgebraicIndependent K x
  · exact (entries_trdeg_lower_bound (x := x) id hi).trans (Nat.le_succ _)
  obtain ⟨i,h⟩ := Obstruction.delete_one hi hd
  have b := entries_trdeg_lower_bound (x := x)
    (Subtype.val : ↥({i}ᶜ : Set I) → I) h
  have c := Set.ncard_compl_add_ncard ({i} : Set I)
  rw [Set.ncard_singleton,Set.ncard] at c
  exact c.ge.trans (Nat.add_le_add_right b 1)

variable (e : J ≃ I ⊕ T)

/-- Substitute the original variable names in a separated polynomial. -/
private def restore :
    MvPolynomial T (MvPolynomial I K) →+* MvPolynomial J K :=
  eval₂Hom (rename (e.symm ∘ Sum.inl)).toRingHom (X ∘ e.symm ∘ Sum.inr)

private theorem restore_separate (p : MvPolynomial J K) :
    restore e (separate e X p) = p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [separate_C,restore,eval₂Hom_C]
    exact rename_C _ _
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | mul_X p j hp =>
    rw [map_mul,map_mul,hp,separate_X]
    congr 1
    cases eq : e j with
    | inl k =>
      change restore e (C (X k)) = X j
      rw [restore,eval₂Hom_C]
      change rename _ (X k) = X j
      rw [rename_X,Function.comp_apply,← eq,e.symm_apply_apply]
    | inr k =>
      change restore e (X k) = X j
      rw [restore,eval₂Hom_X',Function.comp_apply,Function.comp_apply,← eq,e.symm_apply_apply]

private theorem dvd_of_plug_zero {q : MvPolynomial I K}
    (hq : entryIdeal K x = Ideal.span {q}) {p : MvPolynomial J K}
    (hz : plug K e x p = 0) : rename (e.symm ∘ Sum.inl) q ∣ p := by
  have h : C q ∣ separate e X p := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [← Ideal.mem_span_singleton,← hq]
    change aeval x ((separate e X p).coeff i) = 0
    rw [← chart_val,← coeff_map,← coeff_map,separate_val e X p (funext (aeval_X x)),hz]
    rfl
  have d := map_dvd (restore e) h
  rw [restore_separate] at d
  rw [restore,eval₂Hom_C] at d
  exact d

theorem plug_ne_zero_of_derivatives [Finite I] [CharZero K] {p : MvPolynomial J K}
    (hp : Prime p) (mix : ∃ j, e.symm (.inr j) ∈ p.vars)
    (hd : ∀ v : I → L, ∃ (D : Derivation K L L) (t : L), ∀ i, D (x i) + t * w i = v i) :
    plug K e x p ≠ 0 := by
  intro hz
  have := principal_of_derivatives hd
  obtain ⟨q,hq⟩ := Submodule.IsPrincipal.principal (entryIdeal K x)
  change entryIdeal K x = Ideal.span {q} at hq
  have nu : ¬ IsUnit (rename (e.symm ∘ Sum.inl) q) := by
    intro u
    apply (u.map (aeval (Sum.elim x (0 : T → L) ∘ e))).ne_zero
    rw [aeval_rename,show (Sum.elim x (0 : T → L) ∘ e) ∘ (e.symm ∘ Sum.inl) = x from
      funext fun i => by simp]
    exact show q ∈ entryIdeal K x by rw [hq,Ideal.mem_span_singleton]
  obtain ⟨t,he⟩ := dvd_of_plug_zero e hq hz
  have ut := (hp.irreducible.isUnit_or_isUnit he).resolve_left nu
  have div : p ∣ rename (e.symm ∘ Sum.inl) q := by
    rw [he]
    exact (associated_mul_unit_left _ _ ut).dvd
  obtain ⟨i,hi⟩ := mix
  exact omit_var (div.trans (dvd_of_plug_zero e hq (p := pderiv (e.symm (.inr i)) p)
      (by rw [← deriv_plug,hz,map_zero]))) hi

end ThreePlane.Exchange.CutField
