module

public import Schubert.PenFlagBasic
public import Schubert.Intrinsic

@[expose] public section

/-! # Affine frames and the member at infinity -/

noncomputable section
namespace Schubert.PenFlag
open FrameMap FrameInputs Intrinsic PenAvoid Module

variable {α β ι K : Type} [Fintype β] [Field K] {a : ι → ℕ}

/-- A single input runs through the entire interval of subspaces
strictly between the members of a flag of dimension gap two. -/
structure IsPencil (a : ι → ℕ) (i : ι)
    (F : Option K → Target K α β (fun j => Fintype.card β - a j)) : Prop where
  inj : ∀ t j, Function.Injective (frame (F t) j)
  fixed : ∀ t j, j ≠ i → frame (F t) j = frame (F (some 0)) j
  flag : ∃ A M : Submodule K (Ambient K α β),
    finrank K A = Fintype.card β - a i ∧ finrank K M = Fintype.card β - a i + 2 ∧
    A < M ∧ Function.Injective (fun t => planes (F t) i) ∧
    Set.range (fun t => planes (F t) i) = {L | A < L ∧ L < M}

variable (i : ι) [DecidablePred (slots α β a i)] (x v : TgtIdx α β a → K)

/-- Finite members are indexed by `some t` and the member at infinity
by `none`. -/
def family : Option K → Target K α β (fun j => Fintype.card β - a j)
  | none => (tEquiv (a:=a)).symm (infty (slots α β a i) x v)
  | some t => (tEquiv (a:=a)).symm (affine (slots α β a i) x v t)

/-- The full frame with an extra first column for the direction. -/
def extended (x v : TgtIdx α β a → K) (j : ι) :
    (K × K × (Fin (Fintype.card β - a j) → K)) →ₗ[K] Ambient K α β :=
  (LinearMap.toSpanSingleton K _
    ((fun r => v (.inr (.inl (j,r)))), fun s => v (.inl (j,s)))).coprod
      (frame ((tEquiv (a:=a)).symm x) j)

theorem extended_apply (j : ι) (b c : K) (w : Fin (Fintype.card β - a j) → K) :
    extended x v j (b,c,w) =
      b • ((fun r => v (.inr (.inl (j,r)))), fun s => v (.inl (j,s))) +
        frame ((tEquiv (a:=a)).symm x) j (c,w) := rfl

theorem family_zero : family i x v (some 0) = (tEquiv (a:=a)).symm x := by
  rw [family,affine_zero]

theorem frame_coordinates (y : TgtIdx α β a → K) (j : ι) (c : K)
    (w : Fin (Fintype.card β - a j) → K) :
    frame ((tEquiv (a:=a)).symm y) j (c,w) =
      ((fun r => c * y (.inr (.inl (j,r))) +
        ∑ k, y (.inr (.inr (.inl ⟨j,r,k⟩))) * w k),
        fun s => c * y (.inl (j,s)) + ∑ k, y (.inr (.inr (.inr ⟨j,s,k⟩))) * w k) := rfl

theorem family_fixed (t : Option K) (j : ι) (hji : j ≠ i) :
    frame (family i x v t) j = frame (family i x v (some 0)) j := by
  apply LinearMap.ext
  rintro ⟨c,w⟩
  rw [family_zero]
  cases t <;>
    simp [family,frame_coordinates,infty,affine,slots,hji]

/-- Homogeneous coefficients in the two-dimensional quotient, with
the direction coordinate first. -/
def coord {W : Type*} (t : Option K) (c : K) (w : W) : K × K × W :=
  match t with
  | none => (c,0,w)
  | some z => (c*z,c,w)

theorem family_apply (t : Option K) (c : K) (w : Fin (Fintype.card β - a i) → K) :
    frame (family i x v t) i (c,w) = extended x v i (coord t c w) := by
  cases t <;> apply Prod.ext <;> funext j <;>
    simp [coord,extended_apply,family,frame_coordinates,infty,affine,slots] <;> ring

end Schubert.PenFlag
