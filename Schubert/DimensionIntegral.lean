module

public import Schubert.NormalIncidence
public import Mathlib.RingTheory.Ideal.HasGoingUp

@[expose] public section

/-! # Integral extensions preserve the length supremum of prime chains -/

noncomputable section
namespace Schubert.Dimension
open AlgebraicGeometry CategoryTheory Order
universe u


theorem integral {R S : Type u} [CommRing R] [CommRing S] [IsDomain S]
    [Algebra R S] [Algebra.IsIntegral R S] (inj : Function.Injective (algebraMap R S)) :
    ringKrullDim S = ringKrullDim R := by
  apply le_antisymm
  · refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S)) ?_
    intro p q lt
    exact Ideal.IsIntegral.under_lt_under (R:=R) (show p.asIdeal < q.asIdeal from lt)
  · apply iSup_le
    intro l
    obtain ⟨P,hP,hp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
      l.head.asIdeal ((RingHom.injective_iff_ker_eq_bot _).mp inj ▸ bot_le :
        RingHom.ker (algebraMap R S) ≤ l.head.asIdeal)
    have : P.LiesOver l.head.asIdeal := ⟨hp.symm⟩
    obtain ⟨L,h,_⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
    exact h ▸ Order.LTSeries.length_le_krullDim L

end Schubert.Dimension
