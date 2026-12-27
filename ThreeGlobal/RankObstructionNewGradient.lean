module

public import ThreeGlobal.RankObstructionNewGeneral

/-!
# Linear tests on arrow motions

A projective differential vanishes on infinitesimal changes of bases
and on pure extensions at a cut of weight zero. These two rules make
its value on a diagonal block independent of auxiliary projections.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

variable {w : Weight ι n} {D : Set (VectorZ ι n)} {M : Family a L} {N : Family b L}
  {A B I J S T : Subspaces a L} {C E : Subspaces b L}


variable {K : Type} [Field K] [Algebra K L] {P : Family b L}

variable {W Z : Family a L} {X Y : VertexMaps a a L}

structure Gradient (w : Weight ι n) (M : Family a L) where
  test : Family a L →ₗ[L] L
  orbit : ∀ X, test (delta M M X) = 0
  extension : ∀ I, Cut w M I → ∀ W, Window I I W → test W = 0
  varies : ∃ W, test W ≠ 0

theorem Window.sub (u : Window A B W) (v : Window A B Z) : Window A B (W-Z) := by
  refine ⟨fun e x hx => ?_,fun e x => ?_⟩
  · rw [Pi.sub_apply,sub_mulVec,u.1 _ _ hx,v.1 _ _ hx,sub_self]
  rw [Pi.sub_apply,sub_mulVec]
  exact (B _).sub_mem (u.2 e x) (v.2 e x)

def Restricts (A B : Subspaces a L) (X : VertexMaps a a L) : Prop :=
  ∀ v x, x ∈ A v → X v *ᵥ x ∈ B v

structure Localizes (A B : Subspaces a L) (X : VertexMaps a a L) : Prop where
  kill : ∀ v x, x ∈ A v → X v *ᵥ x = 0
  land : ∀ v x, X v *ᵥ x ∈ B v

theorem Localizes.orbit (h : Localizes A B X) (u : keeps M A) (v : keeps M B) :
    Window A B (delta M M X) := by
  constructor
  · intro e x hx
    rw [delta_apply,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,h.kill _ _ (u e x hx),
      h.kill _ x hx,mulVec_zero,sub_self]
  intro e x
  rw [delta_apply,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec]
  exact (B _).sub_mem (h.land _ _) (v e _ (h.land _ _))

theorem restrict_vertex {m n : ℕ} {U V : Submodule L (Fin m → L)}
    {T : Submodule L (Fin n → L)} {Q : Matrix (Fin n) (Fin m) L} (uv : U ≤ V)
    (h : ∀ x, x ∈ V → Q *ᵥ x ∈ T) :
    ∃ P : Matrix (Fin n) (Fin m) L, (∀ x, x ∈ U → P *ᵥ x = 0) ∧
      (∀ x, P *ᵥ x ∈ T) ∧ (∀ x, x ∈ V → Q *ᵥ x - P *ᵥ x ∈ Q.mulVecLin '' (U : Set _)) := by
  obtain ⟨p,hp,ep⟩ := matrix_projection U
  obtain ⟨q,hq,eq⟩ := matrix_projection V
  refine ⟨Q * (q-p),?_,?_,?_⟩
  · intro x hx
    rw [← mulVec_mulVec,sub_mulVec,ep x hx,eq x (uv hx),sub_self,mulVec_zero]
  · intro x
    rw [← mulVec_mulVec,sub_mulVec]
    exact h _ (V.sub_mem (hq x) (uv (hp x)))
  intro x hx
  refine ⟨_,hp x,?_⟩
  rw [mulVecLin_apply,← mulVec_mulVec,sub_mulVec,eq x hx,mulVec_sub,sub_sub_cancel]

theorem restrict_change (ab : A ≤ B) (u : Restricts A A X) (v : Restricts B B X) :
    ∃ Y, Localizes A B Y ∧ Restricts B A (X-Y) := by
  choose Y kill land rest using fun t => restrict_vertex (ab t) (v t)
  refine ⟨Y,⟨kill,land⟩,?_⟩
  intro t x hx
  obtain ⟨z,hz,e⟩ := rest t x hx
  rw [Pi.sub_apply,sub_mulVec,← e]
  exact u _ _ hz

theorem restrict_arrow (ab : A ≤ B) (u : keeps M A) (v : keeps M B) :
    ∃ W, Window A B W ∧ ∀ e x, x ∈ B (armSource e) → (M-W) e *ᵥ x ∈ A (armTarget e) := by
  choose Y kill land rest using fun e => restrict_vertex (ab (armSource e)) (v e)
  refine ⟨Y,⟨kill,land⟩,?_⟩
  intro t x hx
  obtain ⟨z,hz,e⟩ := rest t x hx
  rw [Pi.sub_apply,sub_mulVec,← e]
  exact u _ _ hz

namespace Gradient

variable (d : Gradient w M)

theorem kills (ab : A ≤ B) (u : Cut w M A) (v : Cut w M B)
    (h : Window A B W) (k : ∀ e x, x ∈ B (armSource e) → W e *ᵥ x ∈ A (armTarget e)) :
    d.test W = 0 := by
  choose p land fix using fun t => matrix_projection (B t)
  let V : Family a L := fun e => W e * p (armSource e)
  have rest : Window B B (W-V) := by
    constructor
    · intro e x hx
      rw [Pi.sub_apply,sub_mulVec,show V e = _ from rfl,← mulVec_mulVec,fix _ x hx,sub_self]
    intro e x
    rw [Pi.sub_apply,sub_mulVec,show V e = _ from rfl,← mulVec_mulVec]
    exact (B _).sub_mem (h.2 e _) (h.2 e _)
  have c : Window A A V := by
    constructor
    · intro e x hx
      rw [show V e = _ from rfl,← mulVec_mulVec]
      have z := h.1 e x hx
      rwa [fix _ _ (ab _ hx)]
    intro e x
    rw [show V e = _ from rfl,← mulVec_mulVec]
    exact k _ _ (land _ _)
  have eq := d.extension _ v _ rest
  rwa [map_sub,d.extension _ u _ c,sub_zero] at eq

end Gradient

end ThreePlane.Exchange.Obstruction
