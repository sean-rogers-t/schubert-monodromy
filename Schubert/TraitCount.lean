module

public import Schubert.TraitIndices
public import Schubert.InertiaCard
public import Schubert.InertiaSpecialCard

@[expose] public section

noncomputable section
namespace Schubert.Trait
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

universe u
variable {X Y : Scheme.{u}} {f : X ⟶ Y} {b : Y}


/-- Length and geometric point count differ by exactly one. The residue
isomorphism at the ramified prime is essential in this computation. -/
theorem card_drop (R S : Type u) [CommRing R] [IsLocalRing R] [IsDomain R]
    [CommRing S] [Algebra R S] [Module.Finite R S] [Module.Flat R S]
    [CharZero (maximalIdeal R).ResidueField]
    (h : ∃ p : (maximalIdeal R).primesOver S,
      p.val.ramificationIdx R = 2 ∧ p.val.inertiaDeg R = 1 ∧
      ∀ q : (maximalIdeal R).primesOver S, q ≠ p → q.val.ramificationIdx R = 1) :
    Nat.card (S →ₐ[R] AlgebraicClosure (maximalIdeal R).ResidueField) + 1 =
      Module.finrank R S := by
  classical
  obtain ⟨p,he,hf,ht⟩ := h
  let := (Algebra.QuasiFinite.finite_primesOver (S:=S) (maximalIdeal R)).fintype
  have extra : (∑ q : (maximalIdeal R).primesOver S, if q = p then 1 else 0 : ℕ) = 1 := by simp
  rw [Inertia.special_card,← Ideal.sum_ramification_inertia_eq_finrank (maximalIdeal R) S,
    ← extra,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  by_cases eq : q = p
  · subst q; rw [he,hf,ite_eq_left rfl]
  · rw [ht q eq,ite_eq_right eq,add_zero,one_mul]

end Schubert.Trait
