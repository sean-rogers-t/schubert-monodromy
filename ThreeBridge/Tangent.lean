module

public import ThreeBridge.FiberPoints

/-!
# Intrinsic tangent test on the actual scheme fiber

A nontrivial vertical tangent means failure of injectivity on reduction
of lifts from the dual numbers to the residue field. The full flag
conditions on an individual plane are recovered, in both directions.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open Module ThreePlane.Affine ThreePlane.Frame

open AlgebraicGeometry CategoryTheory ThreePlane.Trait
variable {R L ι : Type} [CommRing R] [Field L] [IsAlgClosed L] {k n m : ℕ}
    {M : ArrayRows ι k n R} {a : ι → Fin k → ℕ}
    {g : ι → Frame L (Fin n)} {y : Spec ↧L ⟶ Spec ↧R}
    {H : Submodule L (Fin n → L)}

open LocalLength

/-- An infinitesimal branch test at a specified geometric point of the base.
Both lifts have the same fixed base, including to first order. -/
def Branch {X Y : Scheme.{0}} (f : X ⟶ Y) (y : Spec ↧L ⟶ Y) : Prop :=
  ¬ Function.Injective (FiberLift.map (f := f) (y := y) (TrivSqZeroExt.fstHom L L L))

omit [IsAlgClosed L] in
theorem dual_finite (L : Type) [Field L] : Module.Finite L (DualNumber L) := by
  let e : DualNumber L ≃ₗ[L] L × L :=
    { toFun := fun x => (x.fst, x.snd)
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective

omit [IsAlgClosed L] in
theorem no_tangent_injective {C : Type} [CommRing C] [Algebra L C]
    (ht : ∀ π : C →ₐ[L] L, ∀ f, First π f → f = 0) :
    Function.Injective (residueMap (A := C) (L := L)) := by
  intro u v h
  have e := (ht _ _ (tangent_first u)).trans (ht _ _ (tangent_first v)).symm
  exact AlgHom.ext fun x => TrivSqZeroExt.ext (AlgHom.congr_fun h x) (LinearMap.congr_fun e x)

theorem branch_chart (hy : AtFlags M y g a m) (hn : n = k + m)
    (h : Solution g a m H) (p : Retraction H)
    (hl : ∀ P ∈ solutions g a m, Disjoint P (LinearMap.ker p.p)) :
    Branch (projection M m) y ↔
      ¬ Function.Injective (residueMap (A := Solution.ringAt p g a m) (L := L)) := by
  have := dual_finite L
  apply not_congr
  constructor
  · intro hi u v he
    apply (graphLifts hy hn h p hl _).injective
    apply hi
    rw [← graphLifts_natural, ← graphLifts_natural]
    exact congrArg (graphLifts hy hn h p hl L) he
  intro hi u v
  let E := graphLifts hy hn h p hl (DualNumber L)
  obtain ⟨u, rfl⟩ := E.surjective u
  obtain ⟨v, rfl⟩ := E.surjective v
  intro he
  apply congrArg E
  apply hi
  apply (graphLifts hy hn h p hl L).injective
  unfold residueMap
  rw [graphLifts_natural, graphLifts_natural]
  exact he

variable {K : Type*} [Field K] [CharZero K] [Algebra K L] [Fintype ι]

theorem branch_iff (hy : AtFlags M y g a m) (shape : Shape a n m)
    (d : Divisorial K g) (fin : (solutions g a m).Finite) :
    Branch (projection M m) y ↔ ∃ P, Solution g a m P ∧ Critical P (steps g a m) := by
  constructor
  · intro hb
    obtain ⟨x, _, _, _⟩ := Function.not_injective_iff.mp hb
    let u := FiberLift.map (TrivSqZeroExt.fstHom L L L) x
    obtain ⟨P,hP⟩ := (planesAtField g a m) (allLifts hy shape.size L u)
    have hp : Solution g a m P := hP
    obtain ⟨p,hl⟩ := hp.common_retraction_of_finite fin
    by_contra he
    apply (branch_chart hy shape.size hp p hl).mp hb
    apply no_tangent_injective
    intro π f hf
    obtain ⟨Q,hq,_,B,hB⟩ := hp.all_points p π
    by_contra hne
    obtain ⟨T,ht⟩ := B.realizes f
    exact he ⟨Q,hq,T,hB.critical shape d hq ht hf hne⟩
  rintro ⟨P,hp,hc⟩
  obtain ⟨p,hl⟩ := hp.common_retraction_of_finite fin
  apply (branch_chart hy shape.size hp p hl).mpr
  obtain ⟨f,hf,hne⟩ := hp.tangentAt p hc
  intro hi
  have he : hf.jet = (TrivSqZeroExt.inlAlgHom L L L).comp (hp.pointAt p) :=
    hi (AlgHom.ext fun _ => rfl)
  exact hne (LinearMap.ext fun x => congrArg TrivSqZeroExt.snd (AlgHom.congr_fun he x))

end ThreePlane.Bridge
