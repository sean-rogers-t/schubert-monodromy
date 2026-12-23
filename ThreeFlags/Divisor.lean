module

public import ThreeFlags.Action
public import ThreeFlags.Extension

/-!
The hypotheses here only require a height-one relation on the strict lower
coordinates, a solution at a generic flag tuple, and a critical solution
over the displayed algebraically closed extension of the divisorial field.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Frame

open Module MvPolynomial

variable {K L F ι : Type*} [Field K] [CharZero K] [Field L] [Field F]
  [Algebra K L] [Algebra K F] [Fintype ι] {n k m : ℕ} {a : ι → Fin k → ℕ}
  {x : ↥(strictIndices ι n) → L} {y₀ : ι × Fin n × Fin n → F}
  {H : Submodule (GaugeField L ι n) (Fin n → GaugeField L ι n)}

theorem flag_divisor_conormal (p : Shape a n m) (hi : AlgebraicIndependent K y₀)
    (h₀ : ∃ H, Solution (cellFrame y₀) a m H)
    (ht : (aeval (R := K) x).ker.height = 1)
    (h : Solution (cellFrame (extendCell x)) a m H)
    (c : Critical H (steps (cellFrame (extendCell x)) a m)) :
    let Ω := GaugeField L ι n
    let g := cellFrame (extendCell x)
    ∃ (ω : Dual Ω (ι → End Ω (Fin n → Ω))) (A : ι → End Ω (Fin n → Ω)),
      Represents ω A ∧ 2 ≤ finrank Ω (shared A) ∧
      ∀ P, Solution g a m P → ∀ X, CriticalAt P (steps g a m) X →
        Normal P (steps g a m) ω ∧ shared A ≤ P ∧ 2 ≤ finrank Ω (action P X).range := by
  obtain ⟨_,hy,hu⟩ := extendCell_spec x ht
  exact cell_conormal p (generic_cell_positive hi h₀) hy hu h c

theorem flag_divisor_branch (p : Shape a n m) (hi : AlgebraicIndependent K y₀)
    (h₀ : ∃ H, Solution (cellFrame y₀) a m H)
    (ht : (aeval (R := K) x).ker.height = 1) (hk : k ≤ 3)
    (h : Solution (cellFrame (extendCell x)) a m H)
    (c : Critical H (steps (cellFrame (extendCell x)) a m)) :
    let Ω := GaugeField L ι n
    let g := cellFrame (extendCell x)
    (solutions g a m).Finite ∧ Nonempty (h.fiberRing ≃ₐ[Ω] DualNumber Ω) ∧
      ∀ P, ∀ hp : Solution g a m P, P ≠ H →
        ¬Critical P (steps g a m) ∧ Nonempty (hp.fiberRing ≃ₐ[Ω] Ω) := by
  obtain ⟨_,hy,hu⟩ := extendCell_spec x ht
  exact cell_branch p (generic_cell_positive hi h₀) hy hu hk h c

end ThreePlane.Frame
