module

public import ThreeGlobal.ExchangeMotion

/-!
# Matching a linear map on one subspace

A prescribed restriction can be split between two target subspaces.
Each summand must vanish on one additional source subspace. Vanishing
of the original restriction on both overlaps suffices.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Triple

open Matrix Module ThreePlane.Pair ThreePlane.Profile

variable {L : Type} [Field L] {m n : ℕ}
  {A B C S T Z : Submodule L (Fin n → L)} {U V W : Submodule L (Fin m → L)}
  {M : Matrix (Fin m) (Fin n) L}

/-- Extend a restriction while prescribing its image and part of its kernel. -/
theorem lift_one (h : M ∈ stable S U) (z : M ∈ stable (S ⊓ T) ⊥) :
    ∃ X ∈ stable ⊤ U, X ∈ stable T ⊥ ∧ M - X ∈ stable S ⊥ := by
  have eq : stable S (⊥ : Submodule L (Fin m → L)) ⊔ stable T ⊥ =
      stable (S ⊓ T) ⊥ := by rw [stable_sup,sup_idem]
  rw [← eq] at z
  obtain ⟨X,hX,Y,hY,rfl⟩ := Submodule.mem_sup.mp z
  obtain ⟨P,hp,fix⟩ := matrix_projection U
  refine ⟨P*Y,fun x _ => ?_,fun x hx => ?_,fun x hx => ?_⟩
  · rw [← mulVec_mulVec]
    exact hp _
  · change _ = 0
    rw [← mulVec_mulVec,show Y *ᵥ x = 0 from hY x hx,mulVec_zero]
  have inU := h x hx
  rw [add_mulVec,show X *ᵥ x = 0 from hX x hx,zero_add] at inU
  change _ = 0
  rw [sub_mulVec,add_mulVec,show X *ᵥ x = 0 from hX x hx,zero_add,
    ← mulVec_mulVec,fix _ inU,sub_self]

/-- Decompose a restriction as a sum of two extensions. -/
theorem lift_two (h : M ∈ stable S (U ⊔ V)) (z : M ∈ stable ((S ⊓ T) ⊔ (S ⊓ Z)) ⊥) :
    ∃ X ∈ stable ⊤ U, X ∈ stable T ⊥ ∧
      ∃ Y ∈ stable ⊤ V, Y ∈ stable Z ⊥ ∧ M - (X + Y) ∈ stable S ⊥ := by
  let F := (S ⊓ T) ⊔ (S ⊓ Z)
  have sub : F ≤ S := sup_le inf_le_left inf_le_left
  obtain ⟨P,hp,fix⟩ := matrix_projection F
  have eq : stable S U ⊔ stable S V = stable S (U ⊔ V) := by rw [stable_sup,inf_idem]
  rw [← eq] at h
  obtain ⟨X,hX,Y,hY,rfl⟩ := Submodule.mem_sup.mp h
  have lift {D : Submodule L (Fin n → L)} {E : Submodule L (Fin m → L)}
      {N : Matrix (Fin m) (Fin n) L} (g : N ∈ stable S E) (sub' : S ⊓ D ≤ F) :
      ∃ R ∈ stable ⊤ E, R ∈ stable D ⊥ ∧ N * (1-P) - R ∈ stable S ⊥ := by
    apply lift_one
    · intro x hx
      rw [← mulVec_mulVec,sub_mulVec,one_mulVec]
      exact g _ (S.sub_mem hx (sub (hp _)))
    intro x hx
    change _ = 0
    rw [← mulVec_mulVec,sub_mulVec,one_mulVec,fix _ (sub' hx),sub_self,mulVec_zero]
  obtain ⟨R,hr,kr,er⟩ := lift hX (show S ⊓ T ≤ F from le_sup_left)
  obtain ⟨Q,hq,kq,eq⟩ := lift hY (show S ⊓ Z ≤ F from le_sup_right)
  refine ⟨R,hr,kr,Q,hq,kq,fun x hx => ?_⟩
  have sum := (stable S (⊥ : Submodule L (Fin m → L))).add_mem er eq
  rw [sub_add_sub_comm,← Matrix.add_mul] at sum
  have hs : ((X+Y)*(1-P) - (R+Q)) *ᵥ x = 0 := sum x hx
  rw [sub_mulVec,← mulVec_mulVec,sub_mulVec,one_mulVec,mulVec_sub,
    show (X+Y) *ᵥ (P *ᵥ x) = 0 from z _ (hp x),sub_zero,← sub_mulVec] at hs
  exact hs

end ThreePlane.Exchange.Triple
