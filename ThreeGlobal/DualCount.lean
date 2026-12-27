module

public import ThreeGlobal.Reduced

/-!
# Degree and reducedness on a finite free trait chart

The generic independent flags have no vertical tangent in any rank.
On a finite free chart the common fiber length therefore equals the number
of geometric generic planes. The special fiber is reduced precisely when
its number of distinct planes reaches this length.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Duality

open ThreePlane.Bridge ThreePlane.Cover ThreePlane.Frame ThreePlane.Trait
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Module
open scoped TensorProduct

variable {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    {n k m : ℕ} {a : ι → Fin k → ℕ}

section Chart

variable {b : Spec ↧(CellRing K ι n)} {S : Type}
    [CommRing S] [Algebra (Ring b) S] [Module.Finite (Ring b) S] [Module.Free (Ring b) S]

/-- The actual base change of a finite free chart has length equal to the
generic degree, for any field over the stalk. -/
theorem generic_card_eq_special_finrank (L : Type) [Field L] [Algebra (Ring b) L]
    (s : Shape a n m) (C : Chart (schubertMap K n m a) b S) :
    Nat.card ↥(solutions (geometricCell K ι n) a m) = finrank L (L ⊗[Ring b] S) := by
  let E := AlgebraicClosure (CellField K ι n)
  obtain ⟨_,_,_,_,he⟩ := affine_generic (CellField K ι n) E b
  have hg := generic_rows K n m a
  have hu := (geometric_cell_finite K s).2
  rw [← he] at hg hu
  rw [← Nat.card_congr ((specialAlgebra C E).planes hg s.size),
    (specialAlgebra C E).not_branch_iff.mp hu, finrank_baseChange, finrank_baseChange]

variable {L : Type} [Field L] [IsAlgClosed L] [Algebra K L] [Algebra (Ring b) L]
    {x : ↥(strictIndices ι n) → L}

/-- A branch is equivalent to a strict drop in distinct planes. This only
uses a single finite free chart and allows arbitrary ramification. -/
theorem incidence_branch_iff_drop_of_chart (s : Shape a n m)
    (C : Chart (schubertMap K n m a) b S)
    (he : point b L = Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom)) :
    Branch (schubertMap K n m a) (Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom)) ↔
      Nat.card ↥(solutions (cellFrame (cellOver L x)) a m) <
        Nat.card ↥(solutions (geometricCell K ι n) a m) := by
  have hs := specRows (aeval (R := K) x).toRingHom (rowSpans_aeval x a m)
  rw [← he] at hs ⊢
  apply not_iff_not.mp
  rw [(specialAlgebra C L).not_branch_iff,
    ← Nat.card_congr ((specialAlgebra C L).planes hs s.size), generic_card_eq_special_finrank L s C]
  have hle := card_algHom_le_finrank L (L ⊗[Ring b] S) L
  omega

end Chart

variable {L : Type} [Field L] [IsAlgClosed L] [Algebra K L]
    {x : ↥(strictIndices ι n) → L}

omit [CharZero K] in
/-- The intrinsic branch test detects the nonreduced geometric fibers
at height one whenever normal trait charts have been supplied. -/
theorem incidence_branch_iff_nonreduced_of_trait (_s : Shape a n m)
    (trait : ∀ (b : Spec ↧(CellRing K ι n)), b.asIdeal.height = 1 →
      ∃ (S : Type) (_ : CommRing S) (_ : Algebra (Ring b) S),
        Module.Finite (Ring b) S ∧ Module.Free (Ring b) S ∧ IsDomain S ∧
          IsIntegrallyClosed S ∧ Nonempty (Chart (schubertMap K n m a) b S))
    (_p : ∃ H, Solution (geometricCell K ι n) a m H)
    (ht : (aeval (R := K) x).ker.height = 1) :
    Branch (schubertMap K n m a) (Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom)) ↔
      ¬ AlgebraicGeometry.IsReduced (pullback (schubertMap K n m a)
        (Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom))) := by
  apply not_iff_not.mp
  rw [not_not]
  let y := (aeval (R := K) x).toRingHom
  obtain ⟨_,_,he⟩ := affine_special y
  obtain ⟨S,_,_,_,_,_,_,⟨C⟩⟩ := trait (affine_prime y) (by rw [affine_prime_ideal]; exact ht)
  rw [← he]
  exact chart_not_branch_iff_reduced C

/-- In any rank, nonreducedness is equivalent to losing at least one
geometric point. The statement does not bound the size of the loss. -/
theorem nonreduced_iff_drop_of_trait (s : Shape a n m)
    (trait : ∀ (b : Spec ↧(CellRing K ι n)), b.asIdeal.height = 1 →
      ∃ (S : Type) (_ : CommRing S) (_ : Algebra (Ring b) S),
        Module.Finite (Ring b) S ∧ Module.Free (Ring b) S ∧ IsDomain S ∧
          IsIntegrallyClosed S ∧ Nonempty (Chart (schubertMap K n m a) b S))
    (p : ∃ H, Solution (geometricCell K ι n) a m H)
    (ht : (aeval (R := K) x).ker.height = 1) :
    ¬ AlgebraicGeometry.IsReduced (pullback (schubertMap K n m a)
        (Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom))) ↔
      Nat.card ↥(solutions (cellFrame (cellOver L x)) a m) <
        Nat.card ↥(solutions (geometricCell K ι n) a m) := by
  refine (incidence_branch_iff_nonreduced_of_trait s trait p ht).symm.trans ?_
  let y := (aeval (R := K) x).toRingHom
  obtain ⟨_,_,he⟩ := affine_special y
  obtain ⟨S,_,_,_,_,_,_,⟨C⟩⟩ := trait (affine_prime y) (by rw [affine_prime_ideal]; exact ht)
  exact incidence_branch_iff_drop_of_chart s C he

end ThreePlane.Duality
