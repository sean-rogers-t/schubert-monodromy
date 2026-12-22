module

public import Schubert.CycleWeights
public import Schubert.ClosedFiber

@[expose] public section

/-! # Fiber cycle with a unique ramified lift of length two -/

noncomputable section
namespace Schubert.Cycles
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Stalk FiberStalk

universe u

variable {X Y : Scheme.{u}} {K : Type u} [Field K]

section
variable (f : X ⟶ Y) (base : Y ⟶ Spec ↧K)
    (y : Spec ↧K ⟶ Y) (sec : y ≫ base = 𝟙 _)

include sec in
theorem lift_length (z : {x : Spec ↧K ⟶ X // x ≫ f = y}) :
    let p := ((ProperOpen.liftSectionEquiv f y) z).val
    Module.length (Trait.Ring (atPoint z.val)) (Double.fiberRingAt f (atPoint z.val)) =
      Module.length (ring p) (ring p) := by
  obtain ⟨z,rfl⟩ := z
  exact Trait.fiber_length f z base sec

variable [IsAlgClosed K] [IsFinite (pullback.snd f y)]

include sec in
theorem fiber_degree (x : Spec ↧K ⟶ X) (fac : x ≫ f = y)
    (l : Module.length (ring (liftPoint f x)) (ring (liftPoint f x)) = 2)
    (r : ∀ z : Spec ↧K ⟶ X, z ≫ f = y → z ≠ x → atPoint z ∈ ProperOpen.etalePart f) :
    letI := finite_source (pullback.snd f y)
    AlgebraicCycle.degree (pullback.snd f y) (fundamental (pullback.snd f y)) =
      Nat.card {x : Spec ↧K ⟶ X // x ≫ f = y} + 1 := by
  let g := pullback.snd f y
  let e := ProperOpen.liftSectionEquiv f y
  let u := e.trans (finitePoints g)
  let t : {x : Spec ↧K ⟶ X // x ≫ f = y} := ⟨x,fac⟩
  rw [Nat.card_congr e]
  apply degree_double g (u t)
  · have cond := sec
    rw [← fac] at cond
    exact (lift_length f base y sec t).symm.trans ((Trait.fiber_length f x base cond).trans l)
  · intro w ne
    obtain ⟨z,rfl⟩ := u.surjective w
    have hn : z.val ≠ x := fun eq => ne (congrArg u (Subtype.ext eq))
    have et := Trait.etale_point (r z.val z.property hn)
    refine (lift_length f base y sec z).symm.trans ?_
    unfold Double.fiberRingAt
    rw [et,Module.length_eq_one_iff,isSimpleModule_iff_isCoatom,← Ideal.isMaximal_def]
    infer_instance

end

end Schubert.Cycles
