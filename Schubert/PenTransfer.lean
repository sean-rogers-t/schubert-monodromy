module

public import Schubert.PenMotion

@[expose] public section

/-! # Comparing the permutation of each loop across a fiber bijection -/

noncomputable section
namespace Schubert.PenMotion
open Equiv
open scoped Classical unitInterval
variable {E E' X X' Y : Type*}
  [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace X] [TopologicalSpace X']
  [TopologicalSpace Y] {p : E → X} {q : E' → X'} (cov : IsCoveringMap p)
  (cov' : IsCoveringMap q) (f : E → E') (g : C(X,X')) (cf : Continuous f)
  (square : ∀ t, q (f t) = g (p t)) (x : X)
  (e : (p ⁻¹' {x}) ≃ (q ⁻¹' {g x})) (agree : ∀ t, (e t).val = f t.val)

include cf square agree

theorem motion_transfer (γ : Path x x) (s : p ⁻¹' {x}) :
    act cov' g γ (e s) = e (cov.monodromyPerm x (.of (.mk γ)) s) := by
  let U := cov.liftPath γ.toContinuousMap s.val (γ.source.trans s.property.symm)
  let V : C(I,E') := (⟨f,cf⟩ : C(E,E')).comp U
  have proj : q ∘ V = γ.map g.continuous := by
    funext t
    change q (f (U t)) = g (γ t)
    rw [square]
    exact congrArg g (congrFun (cov.liftPath_lifts ..) t)
  have start : V 0 = (e s).val := by
    rw [agree]
    exact congrArg f (cov.liftPath_zero ..)
  apply Subtype.ext
  refine (cov'.monodromy_eq_apply_one (γ:=γ.map g.continuous) (e:=e s) (Γ:=V) proj start).trans ?_
  change f (cov.monodromy (.mk γ) s).val = _

  exact (agree _).symm

theorem full_transfer (full : Function.Surjective (cov.monodromyPerm x)) : Full cov' g x := by
  intro π
  obtain ⟨u,hu⟩ := full (e.trans (π.trans e.symm))
  let cu : Path.Homotopic.Quotient x x := u.asHom
  have eq : cov.monodromy cu = ⇑(e.trans (π.trans e.symm)) :=
    congrArg (fun t : Equiv.Perm (p ⁻¹' {x}) => (t : _ → _)) hu
  clear_value cu
  obtain ⟨γ⟩ := cu
  change cov.monodromy (.mk γ) = ⇑(e.trans (π.trans e.symm)) at eq
  refine ⟨γ,Perm.ext fun t => ?_⟩
  obtain ⟨s,rfl⟩ := e.surjective t
  rw [motion_transfer cov cov' f g cf square x e agree]
  change e (cov.monodromy (.mk γ) s) = _
  rw [eq]
  simp

theorem swap_transfer (γ : Path x x)
    (h : (cov.monodromyPerm x (.of (.mk γ))).IsSwap) : (act cov' g γ).IsSwap := by
  obtain ⟨i,j,ij,hij⟩ := h
  refine ⟨e i,e j,e.injective.ne ij,Perm.ext fun t => ?_⟩
  obtain ⟨s,rfl⟩ := e.surjective t
  rw [motion_transfer cov cov' f g cf square x e agree,hij]
  simp [swap_apply_def,apply_ite e]

omit cf square agree in
theorem full_comp (F : C(Y,X')) (j : C(X,Y)) (x : X)
    (h : Full cov' (F.comp j) x) : Full cov' F (j x) := by
  intro π
  obtain ⟨γ,hγ⟩ := h π
  exact ⟨γ.map j.continuous,hγ⟩

end Schubert.PenMotion
