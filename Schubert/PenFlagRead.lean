module

public import Schubert.PenFlagData
import Schubert.IntrinsicVelocity

@[expose] public section

/-! # Reading and assembling adapted frames -/

noncomputable section
namespace Schubert.PenFlag
open FrameMap FrameInputs Intrinsic Module

abbrev Coeff (α β : Type) [Fintype β] {ι : Type} (a : ι → ℕ) :=
  TgtIdx α β a ⊕ TgtIdx α β a

/-- Keep only the direction at the moving column, and all original
columns. This presentation is linear even before imposing independence. -/
abbrev FrameData (K α β : Type) [Field K] [Fintype β] {ι : Type} (a : ι → ℕ) (i : ι) :=
  ((K × K × (Fin (Fintype.card β - a i) → K)) →ₗ[K] Ambient K α β) ×
    (∀ j : {j // j ≠ i}, (K × (Fin (Fintype.card β - a j.val) → K)) →ₗ[K] Ambient K α β)

variable {α β ι K : Type} [Field K] [Fintype β] {a : ι → ℕ}

private theorem extended_add (x v y w : TgtIdx α β a → K) (i : ι) :
    extended (x+y) (v+w) i = extended x v i + extended y w i := by
  apply LinearMap.ext
  rintro ⟨b,c,z⟩
  rw [LinearMap.add_apply,extended_apply,extended_apply,extended_apply,map_add,frame_add]
  rw [add_add_add_comm]
  congr 1
  rw [← smul_add]
  rfl

private theorem extended_smul (s : K) (x v : TgtIdx α β a → K) (i : ι) :
    extended (s • x) (s • v) i = s • extended x v i := by
  apply LinearMap.ext
  rintro ⟨b,c,z⟩
  rw [LinearMap.smul_apply,extended_apply,extended_apply,map_smul,frame_smul,
    smul_add,smul_comm s b]
  rfl

def readFrames (i : ι) : (Coeff α β a → K) →ₗ[K] FrameData K α β a i where
  toFun q := (extended (a:=a) (q ∘ Sum.inl) (q ∘ Sum.inr) i,
    fun j => frame ((tEquiv (a:=a)).symm (q ∘ Sum.inl)) j.val)
  map_add' p q := by
    refine Prod.ext (extended_add (a:=a) (p ∘ Sum.inl) (p ∘ Sum.inr)
      (q ∘ Sum.inl) (q ∘ Sum.inr) i) ?_
    funext j
    change frame ((tEquiv (a:=a)).symm ((p ∘ Sum.inl) + (q ∘ Sum.inl))) j.val = _
    rw [map_add]
    apply LinearMap.ext
    intro c
    rw [frame_add]
    rfl
  map_smul' s p := by
    refine Prod.ext (extended_smul (a:=a) s (p ∘ Sum.inl) (p ∘ Sum.inr) i) ?_
    funext j
    change frame ((tEquiv (a:=a)).symm (s • (p ∘ Sum.inl))) j.val = _
    rw [map_smul]
    apply LinearMap.ext
    intro c
    rw [frame_smul]
    rfl

theorem read_elim (i : ι) (x v : TgtIdx α β a → K) :
    readFrames (a:=a) i (Sum.elim x v) =
      (extended x v i,fun (j : {j // j ≠ i}) => frame ((tEquiv (a:=a)).symm x) j.val) := rfl

/-- No relations among the retained columns are introduced by the
coordinate presentation of the pencil. -/
theorem read_surjective (i : ι) : Function.Surjective (readFrames (K:=K) (α:=α) (β:=β) (a:=a) i) := by
  classical
  rintro ⟨L,M⟩
  let N : Columns K α β (fun j => Fintype.card β - a j) := fun j =>
    if h : j = i then h.symm ▸ L.comp (LinearMap.inr K K _) else M ⟨j,h⟩
  let x := tEquiv (a:=a) (packColumns N)
  let z := L (1,0,0)
  let v : TgtIdx α β a → K
    | .inl (_,s) => z.2 s
    | .inr (.inl (_,r)) => z.1 r
    | .inr (.inr _) => 0
  have e : frame ((tEquiv (a:=a)).symm x) = N := by
    unfold x
    rw [LinearEquiv.symm_apply_apply,frame_pack]
  refine ⟨Sum.elim x v,?_⟩
  rw [read_elim]
  refine Prod.ext ?_ ?_
  · change extended x v i = L
    apply LinearMap.ext
    rintro ⟨b,c,w⟩
    have h : N i = L.comp (LinearMap.inr K K _) := by simp [N]
    rw [extended_apply,e,h]
    change b • L (1,0,0) + L (0,c,w) = L (b,c,w)
    rw [← map_smul,← map_add]
    simp [Prod.smul_mk,Prod.mk_add_mk]
  · funext j
    change frame ((tEquiv (a:=a)).symm x) j.val = M j
    rw [e]
    simp [N,j.property]

end Schubert.PenFlag
