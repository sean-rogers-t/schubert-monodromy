module

public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

/-!
# Transport of full topological monodromy

A pair of paths with the same projection realizes a prescribed motion
on two sheets. Full monodromy transfers across a continuous diagram
which is bijective on one fiber. It also transfers along a path in the
base. All these statements concern the actual fundamental-group action.
-/

noncomputable section
namespace Schubert.Analytic
open scoped unitInterval

variable {E E' X X' : Type*}
  [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace X] [TopologicalSpace X']
  {p : E → X} {q : E' → X'} (cov : IsCoveringMap p)

theorem pair_of_paths {x : X} {P Q P' Q' : p ⁻¹' {x}}
    (U : Path P.val P'.val) (V : Path Q.val Q'.val)
    (same : ∀ t, p (U t) = p (V t)) :
    ∃ γ : FundamentalGroup X x,
      cov.monodromyPerm x γ P = P' ∧ cov.monodromyPerm x γ Q = Q' := by
  let γ : Path x x :=
    ⟨⟨p ∘ U,cov.continuous.comp U.continuous⟩,
      (congrArg p U.source).trans P.property,(congrArg p U.target).trans P'.property⟩
  refine ⟨FundamentalGroup.fromPath (.mk γ),?_,?_⟩
  · exact Subtype.ext ((cov.monodromy_eq_apply_one (γ:=γ) (e:=P) (Γ:=U.toContinuousMap)
      rfl U.source).trans U.target)
  exact Subtype.ext ((cov.monodromy_eq_apply_one (γ:=γ) (e:=Q) (Γ:=V.toContinuousMap)
    (funext fun t => (same t).symm) V.source).trans V.target)

/-- The permutation action over one point is transported by lifting a
path from that point to the next. -/
theorem full_along_path {x y : X} (γ : Path x y)
    (full : Function.Surjective (cov.monodromyPerm x)) :
    Function.Surjective (cov.monodromyPerm y) := by
  let c := Path.Homotopic.Quotient.mk γ
  let e : (p ⁻¹' {x}) ≃ (p ⁻¹' {y}) :=
    { toFun := cov.monodromy c
      invFun := cov.monodromy c.symm
      left_inv := fun t => by
        rw [← cov.monodromy_trans_apply,c.trans_symm,cov.monodromy_refl]
        rfl
      right_inv := fun t => by
        rw [← cov.monodromy_trans_apply,c.symm_trans,cov.monodromy_refl]
        rfl }
  intro π
  obtain ⟨u,hu⟩ := full (e.trans (π.trans e.symm))
  refine ⟨FundamentalGroup.fromPath ((c.symm.trans u.asHom).trans c),Equiv.Perm.ext fun t => ?_⟩
  change cov.monodromy ((c.symm.trans u.asHom).trans c) t = π t
  rw [cov.monodromy_trans_apply,cov.monodromy_trans_apply]
  change e (cov.monodromyPerm x u (e.symm t)) = π t
  rw [hu]
  simp

theorem full_transfer (cov' : IsCoveringMap q)
    (f : E → E') (g : X → X') (cf : Continuous f) (cg : Continuous g)
    (square : ∀ t, q (f t) = g (p t)) (x : X)
    (e : (p ⁻¹' {x}) ≃ (q ⁻¹' {g x})) (agree : ∀ t, (e t).val = f t.val)
    (full : Function.Surjective (cov.monodromyPerm x)) :
    Function.Surjective (cov'.monodromyPerm (g x)) := by
  intro π
  obtain ⟨u,hu⟩ := full (e.trans (π.trans e.symm))
  let cu : Path.Homotopic.Quotient x x := u.asHom
  have eq : cov.monodromy cu = ⇑(e.trans (π.trans e.symm)) :=
    congrArg (fun t : Equiv.Perm (p ⁻¹' {x}) => (t : _ → _)) hu
  clear_value cu
  obtain ⟨γ⟩ := cu
  change cov.monodromy (.mk γ) = ⇑(e.trans (π.trans e.symm)) at eq
  refine ⟨FundamentalGroup.fromPath (.mk (γ.map cg)),Equiv.Perm.ext fun t => ?_⟩
  obtain ⟨s,rfl⟩ := e.surjective t
  let U := cov.liftPath γ.toContinuousMap s.val (γ.source.trans s.property.symm)
  let V : C(I,E') := (⟨f,cf⟩ : C(E,E')).comp U
  have proj : q ∘ V = γ.map cg := by
    funext t
    change q (f (U t)) = g (γ t)
    rw [square]
    exact congrArg g (congrFun (cov.liftPath_lifts ..) t)
  have start : V 0 = (e s).val := by
    rw [agree]
    exact congrArg f (cov.liftPath_zero ..)
  apply Subtype.ext
  refine (cov'.monodromy_eq_apply_one (γ:=γ.map cg) (e:=e s) (Γ:=V) proj start).trans ?_
  change f (cov.monodromy (.mk γ) s).val = _
  rw [← agree,eq]
  simp

end Schubert.Analytic
