module

public import Schubert.PieriRelabel
public import Schubert.PieriBase
public import Schubert.MaximalCount
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# Transfer of the geometric sheet count

Use a transverse family over the algebraic closure of a generic frame
field. Count it once over the chosen ground field and again over the
prime field in any labels. The second count works because the
transverse count theorem requires only regularity and the prescribed
ranks over an algebraically closed extension.

Hence a formula for standard finite labels over the complex numbers
implies the same formula in every labeling over any field of
characteristic zero in the same universe as the complex numbers.
-/

noncomputable section
namespace Schubert.Pieri
open Module Relative Divisorial FrameMap Intrinsic

variable {α β ι α' β' J : Type} [Fintype α] [Fintype β] [Fintype ι]
  [Fintype α'] [Fintype β'] [Fintype J] {a : ι → ℕ}
  (K : Type) [Field K] [CharZero K] (e : J ≃ ι)
  (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
  (cap : ∀ i, a i ≤ Fintype.card β) (total : ∑ i, a i = Fintype.card α * Fintype.card β)
  (hk' : 0 < Fintype.card α')
  (rows : Fintype.card α = Fintype.card α') (cols : Fintype.card β = Fintype.card β')

include hm cap total rows cols

theorem transport_regular {E : Type} [Field E] [Algebra K E] [Algebra ℚ E] [IsAlgClosed E]
    (P : ι → Submodule E (Ambient E α β))
    (rank : ∀ i, finrank E (P i) + a i = Fintype.card β + 1)
    (reg : ∀ H : Solutions (Fintype.card α) P, Regular H.val P) :
    sheetCount K α β a hk = sheetCount ℚ α' β' (a ∘ e) hk' := by
  let g : Ambient E α β ≃ₗ[E] Ambient E α' β' :=
    LinearEquiv.ofFinrankEq _ _ (by simp only [Ambient,finrank_prod,finrank_pi,rows,cols])
  have hm' : 0 < Fintype.card β' := hm.trans_eq cols
  have cap' (j) : (a ∘ e) j ≤ Fintype.card β' := (cap (e j)).trans_eq cols
  have total' : ∑ j, (a ∘ e) j = Fintype.card α' * Fintype.card β' := by
    rw [← rows,← cols,← total]
    exact Equiv.sum_comp e a
  have rank' (j) : finrank E (relabel e g P j) + (a ∘ e) j = Fintype.card β' + 1 := by
    rw [relabel,LinearEquiv.finrank_map_eq,← cols]
    exact rank (e j)
  exact (count_of_regular K hk hm cap total P rank reg).symm.trans
    ((Nat.card_congr (solutionEquiv e g P rows)).trans (count_of_regular ℚ hk' hm' cap'
      total' (relabel e g P) rank' (all_relabel e g P rows reg)))

theorem rational_relabel :
    sheetCount K α β a hk = sheetCount ℚ α' β' (a ∘ e) hk' := by
  let E := AlgebraicClosure (Rational K (TgtIdx α β a))
  let y := mapTarget E (genericFrame K α β a)
  have hy : AlgebraicIndependent K (tEquiv (a:=a) y) :=
    independent_mapTarget E _ (genericFrame_indep K)
  apply transport_regular K e hk hm cap total hk' rows cols (planes y)
  · intro i
    rw [planes,LinearMap.finrank_range_of_inj (generic_frame_injective hk y hy i),
      finrank_prod,finrank_self,finrank_pi,Fintype.card_fin]
    have := cap i
    omega
  · exact fun H => (generic_regular hk hm cap total y hy H).1

theorem geometric_relabel (D : Type) [Field D] [CharZero D] :
    sheetCount K α β a hk = sheetCount D α' β' (a ∘ e) hk' := by
  have hm' : 0 < Fintype.card β' := hm.trans_eq cols
  have cap' (j) : (a ∘ e) j ≤ Fintype.card β' := (cap (e j)).trans_eq cols
  have total' : ∑ j, (a ∘ e) j = Fintype.card α' * Fintype.card β' := by
    rw [← rows,← cols,← total]
    exact Equiv.sum_comp e a
  exact (rational_relabel K e hk hm cap total hk' rows cols).trans
    (rational_relabel (α':=α') (β':=β') D (Equiv.refl J) hk' hm' cap' total' hk' rfl rfl).symm

omit hm cap total rows cols

/-- Transfer a standard finite-label calculation over ℂ to any ordering
of any finite set of inputs in characteristic zero. -/
theorem transfer
    (formula : ∀ (k m s : ℕ) (b : Fin s → ℕ) (hk : 0 < Fintype.card (Fin k))
      (_hm : 0 < Fintype.card (Fin m)) (_cap : ∀ i, b i ≤ Fintype.card (Fin m))
      (_total : ∑ i, b i = Fintype.card (Fin k) * Fintype.card (Fin m)),
      sheetCount ℂ (Fin k) (Fin m) b hk = degree k m b)
    (D : Type) [Field D] [CharZero D] {s : ℕ} (order : Fin s ≃ ι)
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β) (total : ∑ i, a i = Fintype.card α * Fintype.card β) :
    sheetCount D α β a hk = degree (Fintype.card α) (Fintype.card β) (a ∘ order) := by
  have hk' : 0 < Fintype.card (Fin (Fintype.card α)) := by simpa
  have hm' : 0 < Fintype.card (Fin (Fintype.card β)) := by simpa
  have total' : ∑ j, (a ∘ order) j =
      Fintype.card (Fin (Fintype.card α)) * Fintype.card (Fin (Fintype.card β)) := by
    rw [Fintype.card_fin,Fintype.card_fin,← total]
    exact Equiv.sum_comp order a
  exact (geometric_relabel (α':=Fin (Fintype.card α)) (β':=Fin (Fintype.card β))
      D order hk hm cap total hk' (Fintype.card_fin _).symm (Fintype.card_fin _).symm ℂ).trans
    (formula _ _ s _ hk' hm' (fun i => (cap (order i)).trans_eq (Fintype.card_fin _).symm) total')

end Schubert.Pieri
