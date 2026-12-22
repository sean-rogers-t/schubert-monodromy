module

public import Schubert.PenRootsAlgebra
public import Schubert.PenRootsInverse
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

noncomputable section
namespace Schubert.Analytic
open Polynomial Filter
open scoped Topology

variable {I : Type} [Fintype I]

namespace PenRoots

/-!
# Labeling the roots of a pencil

After removing repeated factors, there is a fixed number of distinct roots
on a principal open. At each point continue them separately, shrink the
neighborhood to keep them distinct, then use the degree count to exhaust
the roots at every nearby parameter.
-/

private theorem labels {p : ℂ[X]} {n : ℕ} (hs : p.Separable) (hn : p.natDegree = n) :
    Nonempty (Fin n ≃ {z : ℂ // p.eval z = 0}) := by
  classical
  have hcard : p.roots.toFinset.card = n :=
    (Multiset.toFinset_card_of_nodup (nodup_roots hs)).trans
      ((IsAlgClosed.splits p).natDegree_eq_card_roots.symm.trans hn)
  refine ⟨(Finset.equivFinOfCardEq hcard).symm.trans (Equiv.subtypeEquivRight ?_)⟩
  intro z
  exact Multiset.mem_toFinset.trans (mem_roots hs.ne_zero)

private theorem exhaust {p : ℂ[X]} {n : ℕ} (hs : p.Separable) (hn : p.natDegree = n)
    {r : Fin n → ℂ} (hi : Function.Injective r) (hr : ∀ i, p.eval (r i) = 0) (t : ℂ) :
    p.eval t = 0 ↔ ∃ i, r i = t := by
  obtain ⟨e⟩ := labels hs hn
  let s : Fin n → {z : ℂ // p.eval z = 0} := fun i => ⟨r i, hr i⟩
  have hi' : Function.Injective s := fun _ _ h => hi (congrArg Subtype.val h)
  refine ⟨fun ht => ?_, ?_⟩
  · obtain ⟨i, h⟩ := hi'.surjective_of_finite e ⟨t, ht⟩
    exact ⟨i, congrArg Subtype.val h⟩
  · rintro ⟨i, rfl⟩
    exact hr i

omit [Fintype I] in
private theorem distinct {n : ℕ} {r : Fin n → (I → ℂ) → ℂ} {x : I → ℂ}
    (hc : ∀ i, ContinuousAt (r i) x) (hi : Function.Injective (fun i => r i x)) :
    ∀ᶠ y in 𝓝 x, Function.Injective (fun i => r i y) := by
  suffices ∀ᶠ y in 𝓝 x, ∀ i j, r i y = r j y → i = j from
    this.mono fun _ h _ _ => h _ _
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : i = j
  · exact Eventually.of_forall fun _ _ => h
  have hne : r i x - r j x ≠ 0 := sub_ne_zero.mpr (fun e => h (hi e))
  exact ((hc i).sub (hc j) |>.eventually_ne hne).mono fun _ hy e =>
    (hy (sub_eq_zero.mpr e)).elim

theorem branches (q : Polynomial (MvPolynomial I ℚ)) (x : I → ℂ) (hs : (fiber q x).Separable)
    (hn : (fiber q x).natDegree = q.natDegree) :
    ∃ r : Fin q.natDegree → (I → ℂ) → ℂ,
      ∀ᶠ y in 𝓝 x, Function.Injective (fun i => r i y) ∧
        ∀ i, ContinuousAt (r i) y ∧ (fiber q y).eval (r i y) = 0 := by
  obtain ⟨e⟩ := labels hs hn
  choose r hr h using fun i => branch q x (e i).val hs (e i).property
  have hi : Function.Injective (fun i => r i x) := by
    intro i j hij
    exact e.injective (Subtype.ext ((hr i).symm.trans (hij.trans (hr j))))
  exact ⟨r, (distinct (fun i => (h i).self_of_nhds.1) hi).and (eventually_all.mpr h)⟩

end PenRoots

open PenRoots in
/-- On a principal open defined over the rationals, the zero set in the pencil
coordinate admits a local enumeration by distinct continuous functions. -/
theorem pencil_roots (F : Polynomial (MvPolynomial I ℚ)) (hF : F ≠ 0) :
    ∃ P : MvPolynomial I ℚ, P ≠ 0 ∧ ∀ x : I → ℂ, MvPolynomial.aeval x P ≠ 0 →
      ∃ U : Set (I → ℂ), IsOpen U ∧ x ∈ U ∧
        ∃ (n : ℕ) (r : Fin n → (I → ℂ) → ℂ), (∀ i, ContinuousOn (r i) U) ∧
          ∀ y ∈ U, Function.Injective (fun i => r i y) ∧
            ∀ t : ℂ, F.eval₂ (MvPolynomial.aeval y).toRingHom t = 0 ↔ ∃ i, r i y = t := by
  obtain ⟨q, P, hP, h⟩ := specialize hF ℂ
  refine ⟨P, hP, ?_⟩
  intro x hx
  obtain ⟨hs, hn, _⟩ := h (MvPolynomial.aeval x).toRingHom hx
  obtain ⟨r, hr⟩ := branches q x hs hn
  have hp := (smooth P).continuous.continuousAt.eventually_ne hx
  obtain ⟨U, hU, ho, hxU⟩ := mem_nhds_iff.mp (hp.and hr)
  refine ⟨U, ho, hxU, q.natDegree, r, ?_, ?_⟩
  · exact fun i y hy => ((hU hy).2.2 i).1.continuousWithinAt
  intro y hy
  obtain ⟨hp', hi, hh⟩ := hU hy
  obtain ⟨hs', hn', he⟩ := h (MvPolynomial.aeval y).toRingHom hp'
  exact ⟨hi, fun t => (he t).trans (exhaust hs' hn' hi (fun i => (hh i).2) t)⟩

end Schubert.Analytic

