module

public import Schubert.SheetsComparison

@[expose] public section

/-!
# Counting and acting on unframed geometric solutions

Any field of definition for the independent input planes can be used.
Every permutation obtained over the frame field transfers to the action
over that field of definition. This inclusion suffices for transitivity
and for transferring full symmetry if it is known for frames.
-/

noncomputable section
namespace Schubert.Sheets
open Intrinsic Global Descent FrameMap

universe u

variable {k L F S α β ι : Type u}
  [Field k] [Field L] [Field F] [Field S]
  [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
  [Algebra k F] [Algebra k S] [Algebra F S] [IsScalarTower k F S]
  {y : Target F α β (fun i => Fintype.card β - a i)} {z : SFrame S α β a}

namespace Cover

variable (C : Cover k y z) (B : Inputs L α β (Model.inputRanks α β a))

/-- The framed group acts, up to the specified bijection, through a
subgroup of the unframed permutation group. -/
def Compatible (e : Geometric B ≃ Fiber (a:=a) (AlgebraicClosure F) y) : Prop :=
  ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
    ∃ τ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L, ∀ P : Geometric B,
      e (unframedAction (Nat.add_pos_left C.hk _) B τ P) = C.action σ (e P)

theorem full_of_compatible {e : Geometric B ≃ Fiber (a:=a) (AlgebraicClosure F) y}
    (h : C.Compatible B e) (full : Function.Surjective (C.action (E:=AlgebraicClosure F))) :
    Function.Surjective (unframedAction (K:=AlgebraicClosure L) (Nat.add_pos_left C.hk _) B) := by
  intro π
  obtain ⟨σ,hσ⟩ := full (e.symm.trans (π.trans e))
  obtain ⟨τ,hτ⟩ := h σ
  refine ⟨τ,Equiv.Perm.ext fun P => e.injective ?_⟩
  rw [hτ,hσ]
  simp

theorem unframed [CharZero k] [Algebra L F]
    (desc : mapInputs (algebraMap L F) B =
      inputPoints y (generic_frame_injective C.hk y C.independent)) :
    Finite (Geometric B) ∧ 0 < Nat.card (Geometric B) ∧
    Nat.card (Geometric B) = Module.finrank F S ∧
    (∃ e : Geometric B ≃ Fiber (a:=a) (AlgebraicClosure F) y, C.Compatible B e) ∧
    (∀ P Q : Geometric B, ∃ τ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L,
      unframedAction (Nat.add_pos_left C.hk _) B τ P = Q) := by
  let Ω := AlgebraicClosure F
  let K := AlgebraicClosure L
  let ρ : K →ₐ[L] Ω := IsAlgClosed.lift
  let := ρ.toRingHom.toAlgebra
  have : IsScalarTower L K Ω := IsScalarTower.of_algebraMap_eq' ρ.comp_algebraMap.symm
  have fin := C.finite_inputs B desc
  let e := C.compare (K:=K) (E:=Ω) B desc fin
  have count := (Nat.card_congr e).trans (C.card Ω)
  have := C.finite Ω
  have lift : C.Compatible B e := fun σ =>
    ⟨(σ.restrictScalars L).restrictNormal K,C.compare_action B desc fin σ⟩
  refine ⟨Finite.of_equiv _ e.symm, count.symm ▸ C.degree_pos,count,⟨e,lift⟩,?_⟩
  intro P Q
  obtain ⟨σ,h⟩ := C.transitive (e P) (e Q)
  obtain ⟨τ,hτ⟩ := lift σ
  exact ⟨τ,e.injective ((hτ P).trans h)⟩

end Cover
end Schubert.Sheets
