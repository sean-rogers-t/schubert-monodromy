module

public import ThreeGlobal.RealizePoints

/-!
# The full inner action survives the projection of generic flags
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open ThreePlane.Frame Module Submodule

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {K F L ι : Type} [Field K] [Field F] [Field L] [Algebra F L] {d q n k m : ℕ}
  {z : Vector L n →ₗ[L] Vector L d}

def FixedMatrix (F : Type) [Field F] [Algebra F L] (z : Vector L n →ₗ[L] Vector L d) :=
  ∀ (τ : L ≃ₐ[F] L) v, τ ∘ z v = z (τ ∘ v)

theorem FixedMatrix.conjugate (hz : FixedMatrix F z) (τ : L ≃ₐ[F] L)
    (P : Submodule L (Vector L n)) :
    conjugatePlane τ (P.map z) = (conjugatePlane τ P).map z := by
  apply le_antisymm
  · rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨_,⟨v,hv,rfl⟩,(hz τ v).symm⟩
  rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
  exact ⟨_,⟨v,hv,rfl⟩,hz τ v⟩

variable [Algebra K L] [Algebra K F] [IsScalarTower K F L] [IsAlgClosed L]
  [CharZero K] [IsAlgClosed K] [Fintype ι]
  [Algebra (ParameterRing K ι (Fin (q+n)) d) F]
  [IsFractionRing (ParameterRing K ι (Fin (q+n)) d) F]
  {A M : Submodule K (Vector K d)} {a : ι → Fin k → ℕ}
  {g : Vector L d ≃ₗ[L] Vector L d}

theorem individual_adapted (s : Shape a n m) {h : q+n ≤ d}
    (hc : constants (genericMap (ParameterRing K ι (Fin (q+n)) d) F L) = algebraMap K L)
    (hg : RationalBasis K g) (hz : FixedMatrix F z)
    (ad : Adapted (planeOver (algebraMap K L) A) (planeOver (algebraMap K L) M) h g z) :
    ∃ e : Geo K n m a ≃ projectedPoints F L A M (paddedSteps n q m a) lowerRanks k,
      Individual (geometricAction K n m a) e := by
  let w := genericMap (ParameterRing K ι (Fin (q+n)) d) F L
  obtain ⟨y,hy,field,eq⟩ := unmix hg h (parameter_free hc)
  have ad' : Adapted (planeOver (constants w) A) (planeOver (constants w) M) h g z :=
    by rw [show constants w = algebraMap K L from hc]; exact ad
  have model := models_of_adapted ad' hy eq
  obtain ⟨u,inj,hu⟩ := inner_index h y
  obtain ⟨e,hf,hb⟩ := subtuple_action s inj hy hu ((parameter_base hc).change field)
  let b := e.trans (model.equiv s)
  have transfer (τ : L ≃ₐ[F] L) (P Q : Geo K n m a)
      (move : (e Q).val = conjugatePlane τ (e P).val) :
      (b Q).val = conjugatePlane τ (b P).val := by
    change (e Q).val.map z = conjugatePlane τ ((e P).val.map z)
    rw [move,hz.conjugate]
  refine ⟨b,fun τ => ?_,fun σ => ?_⟩
  · obtain ⟨σ,hσ⟩ := hf τ
    exact ⟨σ,fun P => transfer τ P _ (hσ P)⟩
  obtain ⟨τ,hτ⟩ := hb σ
  exact ⟨τ,fun P => transfer τ P _ (hτ P)⟩

end ThreePlane.Exchange.Realize
