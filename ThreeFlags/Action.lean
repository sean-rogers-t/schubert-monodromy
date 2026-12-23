module

public import ThreeFlags.Cell
public import ThreeCover.Total

/-!
The algebraic comparison on a flag cell. The equations in the special
fiber use the unitriangular flags themselves. The finite affine model
and its pointwise local-ring comparison are explicit hypotheses.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Frame

open Cover Module MvPolynomial
open scoped TensorProduct

variable {K L E₀ ι : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]
  [Field E₀] [Algebra K E₀] [Fintype ι]
  {n k m : ℕ} {a : ι → Fin k → ℕ}
  {y : ι × Fin n × Fin n → L} {y₀ : ι × Fin n × Fin n → E₀}
  {H : Submodule L (Fin n → L)}

theorem generic_cell_positive (hi : AlgebraicIndependent K y₀)
    (h₀ : ∃ H, Solution (cellFrame y₀) a m H) : Positive E₀ a n m := by
  have hd : ∀ i j, y₀ (i,j,j) ≠ 0 := fun i j => hi.ne_zero _
  have he : flagEntries (mixed y₀ hd) = mixEntries y₀ := by
    funext ⟨i,j,r⟩
    exact mixed_apply y₀ hd i j r
  have hmix : AlgebraicIndependent K (flagEntries (mixed y₀ hd)) := by
    rw [he]
    apply entries_independent_of_full_trdeg
    rw [unmix_field K hd]
    exact entries_trdeg_lower_bound (x := y₀) id hi
  obtain ⟨P,hP⟩ := h₀
  exact positive_of_independent hmix
    ⟨P, (solution_change (cell_mixed_steps hd a m)).mp hP⟩

variable (R S F E : Type*) [CommRing R] [CommRing S] [Algebra R S]
  [Field F] [Algebra R F] [Field E] [Algebra F E] [Algebra R E] [IsScalarTower R F E]
  [IsDomain R] [IsDomain S] [Module.Finite R S] [FaithfulSMul R S]
  [IsIntegrallyClosed R] [IsIntegrallyClosed S] [Module.Free R S]
  [CharZero F] [IsFractionRing R F] [IsAlgClosure F E]
  [Algebra R L] [IsAlgClosed L] [CharZero L]

/-- The extra coordinates in y₀ and y allow passage to generic frames.
Only the strict lower coordinates of either tuple define the flags. -/
theorem cell_action (p : Shape a n m) (hi : AlgebraicIndependent K y₀)
    (h₀ : ∃ H, Solution (cellFrame y₀) a m H)
    (hy : cellDivisor K y) (hu : freeGauge K y) (hk : k ≤ 3)
    (h : Solution (cellFrame y) a m H) (c : Critical H (steps (cellFrame y) a m))
    (i : PrimeSpectrum (L ⊗[R] S) ≃ ↥(solutions (cellFrame y) a m))
    (l : ∀ x : PrimeSpectrum (L ⊗[R] S), Localization.AtPrime x.asIdeal ≃ₐ[L] atSolution (i x)) :
    HasSwap (genericAction R S F E) ∧
      (Twice (genericAction R S F E) → Function.Surjective (genericAction R S F E)) := by
  have := IsArtinianRing.of_finite L (L ⊗[R] S)
  obtain ⟨hf,hd,hr⟩ := cell_branch p (generic_cell_positive hi h₀) hy hu hk h c
  let := hf.fintype
  have count : Nat.card (S →ₐ[R] L) + 1 = finrank L (L ⊗[R] S) :=
    card_add_one_eq_finrank (P := fun Q : ↥(solutions (cellFrame y) a m) => atSolution Q)
      (i₀ := ⟨H,h⟩) (compareLocally i l) hd
      (fun Q hQ => (hr Q.val Q.property (fun he => hQ (Subtype.ext he))).2)
  obtain ⟨s,hfin⟩ := swap_of_length R S F E L count
  exact ⟨s, fun dt => Cover.symmetric _ dt s⟩

end ThreePlane.Frame
