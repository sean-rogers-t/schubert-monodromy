module

public import Schubert.InertiaAffine

@[expose] public section

/-! # Restriction to the generic affine fiber

The fraction field embeddings correspond equivariantly to the
generic geometric points. This gives the point count directly
from the rank of the finite algebra.
-/

noncomputable section
namespace Schubert.Inertia

variable (R S F K E : Type*) [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
  [Algebra R S] [Module.Finite R S] [FaithfulSMul R S]
  [Field F] [Algebra R F] [IsFractionRing R F]
  [Field K] [Algebra S K] [IsFractionRing S K]
  [Algebra R K] [Algebra F K] [IsScalarTower R S K] [IsScalarTower R F K]
  [Field E] [Algebra F E] [Algebra R E] [IsScalarTower R F E]

omit [FaithfulSMul R S] in
def genericEquiv : (K →ₐ[F] E) ≃ (S →ₐ[R] E) := by
  let res (g : K →ₐ[F] E) : S →ₐ[R] E :=
    (g.restrictScalars R).comp (IsScalarTower.toAlgHom R S K)
  refine Equiv.ofBijective res ⟨?_,?_⟩
  · intro g h e
    have e' : g.toRingHom = h.toRingHom :=
      IsFractionRing.ringHom_ext (A:=S) fun x => DFunLike.congr_fun e x
    exact AlgHom.ext fun x => DFunLike.congr_fun e' x
  · intro f
    have inj : Function.Injective f := by
      apply (RingHom.injective_iff_ker_eq_bot f.toRingHom).mpr
      apply Ideal.eq_bot_of_under_eq_bot (R:=R)
      ext x
      change f (algebraMap R S x) = 0 ↔ x = 0
      rw [f.commutes,IsScalarTower.algebraMap_apply R F E,
        map_eq_zero_iff _ (algebraMap F E).injective,IsFractionRing.to_map_eq_zero_iff]
    let g : K →ₐ[R] E := IsFractionRing.liftAlgHom inj
    have comm : g.toRingHom.comp (algebraMap F K) = algebraMap F E := by
      apply IsFractionRing.ringHom_ext (A:=R)
      intro r
      change g (algebraMap F K (algebraMap R F r)) = algebraMap F E (algebraMap R F r)
      rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,g.commutes]
    let t : K →ₐ[F] E := { g.toRingHom with commutes' := fun x => DFunLike.congr_fun comm x }
    exact ⟨t,AlgHom.ext fun x =>
      IsFractionRing.lift_algebraMap (K:=K) (g:=f.toRingHom) inj x⟩

omit [FaithfulSMul R S] in
theorem genericEquiv_action (σ : E ≃ₐ[F] E) (f : K →ₐ[F] E) :
    genericEquiv R S F K E (σ.toAlgHom.comp f) =
      (σ.restrictScalars R).toAlgHom.comp (genericEquiv R S F K E f) := rfl

theorem card [CharZero F] [IsAlgClosure F E] :
    Nat.card (S →ₐ[R] E) = Module.finrank R S := by
  let K := FractionRing S
  have tors : Module.IsTorsionFree R S :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective R S)
  have inj : Function.Injective (algebraMap R K) := by
    rw [IsScalarTower.algebraMap_eq R S K]
    exact (IsFractionRing.injective S K).comp (FaithfulSMul.algebraMap_injective R S)
  let : Algebra F K := (IsFractionRing.lift (K:=F) inj).toAlgebra
  have : IsScalarTower R F K :=
    IsScalarTower.of_algebraMap_eq fun r => (IsFractionRing.lift_algebraMap inj r).symm
  have : FiniteDimensional F K := FiniteDimensional.of_finrank_pos (by
    rw [IsFractionRing.finrank_eq R F S K]
    exact Module.finrank_pos_iff.mpr inferInstance)
  have : IsAlgClosed E := IsAlgClosure.isAlgClosed F
  rw [← Nat.card_congr (genericEquiv R S F K E),Nat.card_eq_fintype_card,AlgHom.card,
    IsFractionRing.finrank_eq R F S K]

end Schubert.Inertia
