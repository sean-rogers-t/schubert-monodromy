module

public import ThreeGlobal.ExchangeCovWitness
public import ThreeGlobal.ExchangeCovExtension
import Mathlib.Algebra.CharZero.Infinite

/-!
# Covariance of the intrinsic mixed equation

One integral weight works over every extension, also at special
representations. The equality is of polynomial vectors. Association
is a consequence and is meaningful even for the zero vector.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix MvPolynomial ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Obstruction Block CutField

variable {K L E R S ι J T : Type} [Field K] [Field L] [Field E] [Algebra K E] [Algebra K L]
    [CommRing R] [CommRing S] {n : ℕ} {h z : ArmVertex ι n → ℕ}

open Branch Branch.FrameLaw

variable [Fintype ι] {e : J ≃ Block.Index h ⊕ T} {p : MvPolynomial J K}

/-- The weight is chosen before the extension field and the two families. -/
theorem Branch.FrameLaw.Stable.covariance [CharZero K] (s : Stable e p) :
    ∃ σ : VectorZ ι n, ∀ (F : Type) [Field F] [Algebra K F], Covariant F e p σ := by
  obtain ⟨σ,law⟩ := s.over_constants
  exact ⟨σ,fun _ _ _ => covariant_of_law law⟩

theorem Obstruction.Covariant.associated {σ : VectorZ ι n} (k : Covariant L e p σ)
    {M N : Family h L} {U : VertexMaps h h L}
    (hu : ∀ v, (U v).det ≠ 0) (f : Intertwines M N U) :
    Associated (plug K e (values M) p) (plug K e (values N) p) := by
  have nz : factor σ U ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ => zpow_ne_zero _ (hu v)
  have unit : IsUnit (C (factor σ U) : MvPolynomial T L) :=
    (isUnit_iff_ne_zero.mpr nz).map C
  exact ⟨unit.unit,(mul_comm _ _).trans (k M N U hu f).symm⟩

/-- Separate frame covariance for both coefficient invariants at a rank
divisor, in the original direction of the arrows. -/
theorem Branch.RankDivisor.covariance [CharZero K] {H : Family h E} {Z : Family z E}
    {b : VectorZ ι n} {q : MvPolynomial (Block.Index h ⊕ Block.Index z) K}
    (d : RankDivisor K H Z b)
    (eq : entryIdeal K (Sum.elim (values H) (values Z)) = Ideal.span {q})
    (nq : q ≠ 0) (mem : q ∈ incidenceIdeal K h z b) :
    ∃ σ τ : VectorZ ι n, ∀ (F : Type) [Field F] [Algebra K F],
      Covariant (a := h) F (Equiv.refl _) q σ ∧
      Covariant (a := z) F (Equiv.sumComm _ _) q τ := by
  obtain ⟨l,r⟩ := stable_both d eq nq mem
  obtain ⟨σ,u⟩ := l.covariance
  obtain ⟨τ,v⟩ := r.covariance
  exact ⟨σ,τ,fun F _ _ => ⟨u F,v F⟩⟩

end ThreePlane.Exchange
