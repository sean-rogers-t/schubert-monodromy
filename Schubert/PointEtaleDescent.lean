module

public import Schubert.PointEtaleSupport
public import Mathlib.RingTheory.Extension.Cotangent.BaseChange

@[expose] public section

/-!
# Descent of étaleness from a prime of a flat base change

Use the support description of the étale locus, with the two base-change
isomorphisms for Kähler differentials and first cotangent homology.
No assumptions are made about residue field degrees.
-/

noncomputable section
namespace Schubert.Witness
open TensorProduct

variable {R A T : Type*} [CommRing R] [CommRing A] [CommRing T]
  [Algebra R A] [Algebra R T] [Module.Flat R T]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- A point of a flat base change at which the morphism is étale necessarily
lies over an étale point of the original morphism. -/
theorem etaleAt_of_flat_baseChange
    (p : Ideal A) [p.IsPrime] (q : Ideal (T ⊗[R] A)) [q.IsPrime]
    (lies : Ideal.comap (Algebra.TensorProduct.includeRight (R:=R) (A:=T) (B:=A)).toRingHom q = p)
    (et : Algebra.IsEtaleAt T q) : Algebra.IsEtaleAt R p := by
  let P : PrimeSpectrum A := ⟨p,inferInstance⟩
  let Q : PrimeSpectrum (T ⊗[R] A) := ⟨q,inferInstance⟩
  change Q ∈ Algebra.etaleLocus T (T ⊗[R] A) at et
  change P ∈ Algebra.etaleLocus R A
  rw [Algebra.etaleLocus_eq_compl_support] at et ⊢
  constructor
  · exact fun hp => et.1 (support_of_flat_baseChange P Q lies
      (KaehlerDifferential.map R T A (T ⊗[R] A))
      (KaehlerDifferential.tensorKaehlerEquivBase R T A (T ⊗[R] A))
      (KaehlerDifferential.tensorKaehlerEquivBase_tmul R T A (T ⊗[R] A)) hp)
  · exact fun hp => et.2 (support_of_flat_baseChange P Q lies
      (Algebra.H1Cotangent.map R T A (T ⊗[R] A))
      (Algebra.tensorH1CotangentOfFlat R A T)
      (Algebra.tensorH1CotangentOfFlat_tmul R A T) hp)

end Schubert.Witness
