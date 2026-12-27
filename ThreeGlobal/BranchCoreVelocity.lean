module

public import ThreeGlobal.BranchCoreCuts
public import ThreeGlobal.BranchArrowSignSpan

import Schubert.PenSimpleGeneric

/-!
# A split representative for the velocity of a subspace

Use a projection to arrange that the velocity factors through the
subspace and lands in its complement. A partial inverse then kills
the subspace and has image in it.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open ThreePlane.Cover

namespace Branch

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}

variable {I S : Packet ι n L} {W : Submodule L (Motions ι n L)}


variable {m : ℕ}

structure SplitRate (D : Derivation K L L) (U : Submodule L (Fin m → L))
    (A B : Matrix (Fin m) (Fin m) L) : Prop where
  along : Along D A U
  lands : ∀ x, B *ᵥ x ∈ U
  vanishes : ∀ x ∈ U, B *ᵥ x = 0
  inverse : ∀ x, A *ᵥ (B *ᵥ (A *ᵥ x)) = A *ᵥ x

theorem split_rate_exists (D : Derivation K L L) (U : Submodule L (Fin m → L)) :
    ∃ A B, SplitRate D U A B := by
  obtain ⟨P,hp,hfix⟩ := matrix_projection U
  obtain ⟨X,hx⟩ := one_velocity D U
  let A := (1-P) * X * P
  obtain ⟨G,hg⟩ := inner_inverse A
  refine ⟨A,P * G * (1-P),?_,?_,?_,?_⟩
  · intro x h
    unfold A
    rw [← mulVec_mulVec, hfix _ h, ← mulVec_mulVec,sub_mulVec,
      one_mulVec,sub_sub_eq_add_sub,add_sub_right_comm]
    exact U.add_mem (hx x h) (hp _)
  · intro x
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact hp _
  · intro x h
    rw [← mulVec_mulVec,sub_mulVec,one_mulVec,hfix x h,sub_self,mulVec_zero]
  intro x
  have kill : P *ᵥ (A *ᵥ x) = 0 := by
    unfold A
    rw [← mulVec_mulVec,← mulVec_mulVec,sub_mulVec,one_mulVec,mulVec_sub,
      hfix _ (hp _),sub_self]
  have e : (P * G * (1-P)) *ᵥ (A *ᵥ x) = P *ᵥ (G *ᵥ (A *ᵥ x)) := by
    rw [← mulVec_mulVec,sub_mulVec,one_mulVec,kill,sub_zero,← mulVec_mulVec]
  rw [e]
  refine Eq.trans ?_ (hg x)
  unfold A
  rw [← mulVec_mulVec, hfix _ (hp _), mulVec_mulVec]

end Branch

end ThreePlane.Exchange
