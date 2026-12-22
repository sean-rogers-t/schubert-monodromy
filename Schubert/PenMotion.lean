module

public import Schubert.MonodromyTransfer
public import Schubert.PenTopoBasic
public import Schubert.SheetsSymmetric

@[expose] public section

/-! # From an ambient permutation group to one pencil

Use homotopies of loops in a family of punctured lines. The maps below act
on the fibers of the original covering. There is no change to an auxiliary
cover with labels on its solutions.
-/

noncomputable section
namespace Schubert.PenMotion
open Equiv PenTopo
open scoped Classical unitInterval

variable {E X Y B : Type*} [TopologicalSpace E] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace B]
  {p : E → X} (cov : IsCoveringMap p)

def act (f : C(Y,X)) {x : Y} (γ : Path x x) : Perm (p ⁻¹' {f x}) :=
  cov.monodromyPerm (f x) (.of (.mk (γ.map f.continuous)))

def Full (f : C(Y,X)) (x : Y) : Prop :=
  ∀ π : Perm (p ⁻¹' {f x}), ∃ γ : Path x x, act cov f γ = π

theorem act_trans (f : C(Y,X)) {x : Y} (α β : Path x x) :
    act cov f (α.trans β) = act cov f β * act cov f α := by
  apply Perm.ext
  intro z
  change cov.monodromy (.mk ((α.trans β).map f.continuous)) z = _
  rw [Path.map_trans, Path.Homotopic.Quotient.mk_trans, cov.monodromy_trans_apply]
  rfl

theorem act_refl (f : C(Y,X)) (x : Y) :
    act cov f (Path.refl x) = 1 := by
  apply Perm.ext
  intro z
  change cov.monodromy (.refl (f x)) z = _
  rw [cov.monodromy_refl]
  rfl

theorem act_homotopic (f : C(Y,X)) {x : Y} {α β : Path x x} (h : α.Homotopic β) :
    act cov f α = act cov f β := by
  have he : Path.Homotopic.Quotient.mk (α.map f.continuous) =
      .mk (β.map f.continuous) := Quotient.sound (h.map f)
  unfold act
  rw [he]

theorem pair_perm {A : Type*} {i j a b : A} (ij : i ≠ j) (ab : a ≠ b) :
    ∃ ρ : Perm A, ρ i = a ∧ ρ j = b := by
  let τ := swap i a
  have ti : τ i = a := swap_apply_left _ _
  have tj : a ≠ τ j := ti ▸ τ.injective.ne ij
  exact ⟨swap (τ j) b * τ, by rw [Perm.mul_apply,ti,swap_apply_of_ne_of_ne tj ab],
    swap_apply_left _ _⟩

variable {G : B → ℂ → Prop} (f : C(Total G,X))

def Movable (G : B → ℂ → Prop) : Prop :=
  ∀ {x y : Total G} (γ : Path x y) (ℓ : Path (vertical x) (vertical x)),
    ∃ m : Path (vertical y) (vertical y),
      ((ℓ.map (incl G x.val.1).continuous).trans γ).Homotopic
        (γ.trans (m.map (incl G y.val.1).continuous))

abbrev line (x : Total G) := f.comp (incl G x.val.1)

theorem carry (move : Movable G) {x y : Total G} (γ : Path x y)
    (ℓ : Path (vertical x) (vertical x)) :
    ∃ m : Path (vertical y) (vertical y), ∀ z : p ⁻¹' {f x},
      cov.monodromy (.mk (γ.map f.continuous)) (act cov (line f x) ℓ z) =
        act cov (line f y) m (cov.monodromy (.mk (γ.map f.continuous)) z) := by
  obtain ⟨m,hm⟩ := move γ ℓ
  refine ⟨m, fun z => ?_⟩
  have h := hm.map f
  erw [Path.map_trans,Path.map_trans] at h
  exact (cov.monodromy_trans_apply (.mk (ℓ.map (line f x).continuous)) (.mk (γ.map f.continuous)) z).symm.trans
    ((congrArg (fun c : Path.Homotopic.Quotient (f x) (f y) => cov.monodromy c z)
      (Quotient.sound h)).trans (cov.monodromy_trans_apply (.mk (γ.map f.continuous))
        (.mk (m.map (line f y).continuous)) z))

/-- The conjugates of one vertical transposition generate all permutations. -/
theorem full_of_vertical_swap (move : Movable G) (x : Total G) [Finite (p ⁻¹' {f x})]
    (all : Full cov f x) (ℓ : Path (vertical x) (vertical x))
    (sw : (act cov (line f x) ℓ).IsSwap) : Full cov (line f x) (vertical x) := by
  let : Finite (p ⁻¹' {(line f x) (vertical x)}) := ‹Finite (p ⁻¹' {f x})›
  obtain ⟨i,j,ij,sij⟩ := sw
  intro π
  induction π using Perm.swap_induction_on with
  | one => exact ⟨_, act_refl cov _ _⟩
  | swap_mul π a b hab ih =>
    obtain ⟨α,ha⟩ := ih
    obtain ⟨ρ,si,sj⟩ := pair_perm ij hab
    obtain ⟨γ,hγ⟩ := all ρ
    obtain ⟨m,hm⟩ := carry cov f move γ ℓ
    have comm : ρ * act cov (line f x) ℓ = act cov (line f x) m * ρ := by
      rw [← hγ]
      exact Perm.ext hm
    rw [sij,mul_swap_eq_swap_mul,si,sj] at comm
    refine ⟨α.trans m,?_⟩
    rw [act_trans,ha,← mul_right_cancel comm]

theorem full_line_along (move : Movable G) {x y : Total G} (γ : Path x y)
    (full : Full cov (line f x) (vertical x)) : Full cov (line f y) (vertical y) := by
  let c := Path.Homotopic.Quotient.mk (γ.map f.continuous)
  let e : (p ⁻¹' {f x}) ≃ (p ⁻¹' {f y}) :=
    { toFun := cov.monodromy c
      invFun := cov.monodromy c.symm
      left_inv := fun t => by
        rw [← cov.monodromy_trans_apply,c.trans_symm,cov.monodromy_refl]
        rfl
      right_inv := fun t => by
        rw [← cov.monodromy_trans_apply,c.symm_trans,cov.monodromy_refl]
        rfl }
  intro π
  obtain ⟨ℓ,hℓ⟩ := full (e.trans (π.trans e.symm))
  obtain ⟨m,hm⟩ := carry cov f move γ ℓ
  refine ⟨m,Perm.ext fun t => ?_⟩
  obtain ⟨z,rfl⟩ := e.surjective t
  change act cov (line f y) m (e z) = π (e z)
  have a : e (act cov (line f x) ℓ z) = act cov (line f y) m (e z) := hm z
  rw [← a,hℓ]
  exact e.apply_symm_apply _

end Schubert.PenMotion
