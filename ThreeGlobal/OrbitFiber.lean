module

public import ThreeGlobal.Absolute
public import ThreeGlobal.Stage

/-!
# The fibers of simultaneous specialization are the absolute inertia orbits

For a normal finite domain, two generic embeddings agree after reduction
if and only if one is carried to the other by inertia at this very place.
Normality brings every integral element in the fraction field of the
first embedding back into the original domain.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Place

open ThreePlane.Cover

variable {R S F E L X Y : Type} [CommRing R] [CommRing S] [Algebra R S]
  [Field E] [Field F] [Field L] [Algebra R L] [Algebra R F] [Algebra R E] [Algebra F E]
  [IsScalarTower R F E] [IsDomain R] [IsFractionRing R F]
  [CharZero L] [IsAlgClosure F E] [CharZero F] [IsDomain S] [Module.Finite R S]
  [FaithfulSMul R S] [IsIntegrallyClosed S]

/-- A fixed place, not merely some unspecified element of the full Galois group. -/
theorem reduce_eq_iff (ψ : integralClosure R E →ₐ[R] L) (f g : S →ₐ[R] E) :
    reduce ψ f = reduce ψ g ↔ ∃ σ : E ≃ₐ[F] E, Inertial ψ σ ∧ genericAction R S F E σ f = g := by
  constructor
  · intro h
    let K := FractionRing S
    have inj : Function.Injective (algebraMap R K) := by
      rw [IsScalarTower.algebraMap_eq R S K]
      exact (IsFractionRing.injective S K).comp (FaithfulSMul.algebraMap_injective R S)
    let : Algebra F K := (IsFractionRing.lift (K := F) inj).toAlgebra
    have : IsScalarTower R F K :=
      IsScalarTower.of_algebraMap_eq fun r => (IsFractionRing.lift_algebraMap inj r).symm
    have : IsGalois F E := IsAlgClosure.isGalois F E
    obtain ⟨u, rfl⟩ := (Schubert.Inertia.genericEquiv R S F K E).surjective f
    let f := Schubert.Inertia.genericEquiv R S F K E u
    obtain ⟨τ, rfl⟩ := genericAction_transitive R S F E f g
    obtain ⟨σ, hi, he⟩ := lift_inertial u.fieldRange ψ τ (by
      intro x hx
      obtain ⟨y, hy⟩ := AlgHom.mem_fieldRange.mp hx
      have hint : IsIntegral R y := by
        apply (isIntegral_algHom_iff (u.restrictScalars R) u.injective).mp
        change IsIntegral R (u y)
        rw [hy]
        exact x.property
      obtain ⟨z, hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
        (hint.tower_top (A := S))
      have hzx : integralLift f z = x := Subtype.ext ((congrArg u hz).trans hy)
      rw [← hzx]
      exact (DFunLike.congr_fun h z).symm)
    exact ⟨σ, hi, AlgHom.ext fun z => he (f z) ⟨algebraMap S K z, rfl⟩⟩
  · rintro ⟨σ, hi, rfl⟩
    exact (reduce_inertial hi f).symm

/-- After identifying both fibers, a single map realizes the orbit quotient. -/
theorem specializes_exactly [IsIntegrallyClosed R] [IsAlgClosed L]
    (ψ : integralClosure R E →ₐ[R] L)
    (ρ : (E ≃ₐ[F] E) →* Equiv.Perm X)
    (e : (S →ₐ[R] E) ≃ X) (d : (S →ₐ[R] L) ≃ Y)
    (he : ∀ σ f, e (genericAction R S F E σ f) = ρ σ (e f)) :
    ∃ p : X → Y, Function.Surjective p ∧
      ∀ u v, p u = p v ↔ ∃ σ, Inertial ψ σ ∧ ρ σ u = v := by
  have onto' : Function.Surjective (reduce (S := S) ψ) := by
    intro x
    obtain ⟨f,hf⟩ := onto R S F E L ψ x
    exact ⟨(integralClosure R E).val.comp f, (reduce_lift ψ f).trans hf⟩
  refine ⟨d ∘ reduce ψ ∘ e.symm,d.surjective.comp (onto'.comp e.symm.surjective),?_⟩
  intro u v
  change d (reduce ψ (e.symm u)) = d (reduce ψ (e.symm v)) ↔ _
  rw [d.injective.eq_iff, reduce_eq_iff (F := F)]
  refine exists_congr fun σ => and_congr_right fun _ => ?_
  rw [← e.injective.eq_iff (a := genericAction R S F E σ (e.symm u)), he,
    e.apply_symm_apply, e.apply_symm_apply]

end ThreePlane.Place
