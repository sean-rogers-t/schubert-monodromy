module

public import ThreeGlobal.RankObstructionQuiet

/-!
# Kernels and images in a semistable family

A map from B to the quotient by C is represented by ambient matrices
commuting with the arrows on B modulo C. The map induces a rank
preserving correspondence between the interval over the kernel and
the interval under the image.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

variable {w : Weight ι n} {D : Set (VectorZ ι n)} {M : Family a L} {N : Family b L}
  {A B I J S T : Subspaces a L} {C E : Subspaces b L}

def MapMod (M : Family a L) (N : Family b L) (B : Subspaces a L) (C : Subspaces b L)
    (X : VertexMaps a b L) : Prop :=
  ∀ e x, x ∈ B (armSource e) →
    (X (armTarget e) *ᵥ (M e *ᵥ x) - N e *ᵥ (X (armSource e) *ᵥ x)) ∈ C (armTarget e)

namespace MapMod

def pull (X : VertexMaps a b L) (B : Subspaces a L) (C : Subspaces b L) : Subspaces a L :=
  fun v => B v ⊓ (C v).comap (X v).mulVecLin

def push (X : VertexMaps a b L) (C : Subspaces b L) (B : Subspaces a L) : Subspaces b L :=
  fun v => C v ⊔ (B v).map (X v).mulVecLin

variable {X : VertexMaps a b L}

theorem pull_le : pull X B C ≤ B := fun _ => inf_le_left

theorem le_push : C ≤ push X C B := fun _ => le_sup_left

theorem pull_mono : Monotone (pull X B) :=
  fun _ _ le v => inf_le_inf le_rfl (Submodule.comap_mono (le v))

theorem push_mono : Monotone (push X C) :=
  fun _ _ le v => sup_le_sup le_rfl (Submodule.map_mono (le v))

theorem le_pull (ab : A ≤ B) (hc : ∀ v x, x ∈ A v → X v *ᵥ x ∈ C v) :
    A ≤ pull X B C := fun v x hx => ⟨ab v hx,hc v x hx⟩

theorem push_le (ce : C ≤ E) (he : ∀ v x, x ∈ B v → X v *ᵥ x ∈ E v) :
    push X C B ≤ E :=
  fun v => sup_le (ce v) (Submodule.map_le_iff_le_comap.mpr (he v))

theorem mem_push (v) {x} (hx : x ∈ B v) : X v *ᵥ x ∈ push X C B v :=
  Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨_,hx,rfl⟩)

theorem pull_push (l : pull X B C ≤ A) (r : A ≤ B) : pull X B (push X C A) = A := by
  refine le_antisymm ?_ (le_pull r (fun v _ hx => mem_push _ hx))
  intro v x hx
  obtain ⟨u,hu,_,⟨y,hy,rfl⟩,he⟩ := Submodule.mem_sup.mp hx.2
  have hm : x - y ∈ pull X B C v := by
    refine ⟨(B _).sub_mem hx.1 (r _ hy),?_⟩
    change (X v).mulVecLin (x - y) ∈ C v
    rw [map_sub,← he,add_sub_cancel_right]
    exact hu
  exact sub_add_cancel x y ▸ (A v).add_mem (l v hm) hy

theorem push_pull (l : C ≤ E) (r : E ≤ push X C B) : push X C (pull X B E) = E := by
  refine le_antisymm (push_le l (fun _ _ hx => hx.2)) ?_
  intro v x hx
  obtain ⟨u,hu,_,⟨y,hy,rfl⟩,eq⟩ := Submodule.mem_sup.mp (r v hx)
  have h : y ∈ pull X B E v := by
    refine ⟨hy,?_⟩
    have hu' := (E v).sub_mem hx (l _ hu)
    rw [← eq,add_sub_cancel_left] at hu'
    exact hu'
  exact Submodule.mem_sup.mpr ⟨u,hu,_,⟨y,h,rfl⟩,eq⟩

theorem ranks_eq (X : VertexMaps a b L) (B : Subspaces a L) (C : Subspaces b L) :
    ranks B - ranks (pull X B C) = ranks (push X C B) - ranks C :=
  funext fun v => dim_image (X v).mulVecLin (B v) (C v)

theorem ranks_push (l : pull X B C ≤ A) (r : A ≤ B) :
    ranks A - ranks (pull X B C) = ranks (push X C A) - ranks C := by
  have e : pull X A C = pull X B C := by
    refine le_antisymm (le_pull ?_ (fun _ _ hx => hx.2)) (le_pull l (fun _ _ hx => hx.2))
    exact pull_le.trans r
  rw [← e,ranks_eq]

theorem restrict (h : MapMod M N B C X) (l : A ≤ B) (r : C ≤ E) : MapMod M N A E X :=
  fun e x hx => r _ (h e x (l _ hx))

theorem keep_pull (h : MapMod M N B C X) (hb : keeps M B) (hc : keeps N C) :
    keeps M (pull X B C) := by
  intro e x hx
  refine ⟨hb e x hx.1,?_⟩
  have hy := (C _).add_mem (h e x hx.1) (hc e _ hx.2)
  rw [mulVecLin_apply,sub_add_cancel] at hy
  exact hy

theorem keep_push (h : MapMod M N B C X) (hb : keeps M B) (hc : keeps N C) :
    keeps N (push X C B) := by
  intro e z hz
  obtain ⟨y,hy,_,⟨x,hx,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz
  rw [mulVec_add,mulVecLin_apply]
  refine (push X C B _).add_mem (Submodule.mem_sup_left (hc e y hy)) ?_
  have g := (push X C B _).sub_mem (mem_push _ (hb e x hx))
    (Submodule.mem_sup_left (h e x hx))
  rw [sub_sub_cancel] at g
  exact g

theorem weight (h : MapMod M N B C X) (s : Semistable w M) (t : Semistable w N)
    (hb : Cut w M B) (hc : Cut w N C) :
    Cut w M (pull X B C) ∧ Cut w N (push X C B) := by
  have i := h.keep_pull hb.keep hc.keep
  have j := h.keep_push hb.keep hc.keep
  have hi := s.nonneg _ i
  have hj := t.nonneg _ j
  have he := congrArg w (ranks_eq X B C)
  rw [map_sub,map_sub,hb.zero,hc.zero] at he
  exact ⟨⟨i,by omega⟩,⟨j,by omega⟩⟩

def intervals (h : MapMod M N B C X) (s : Semistable w M) (t : Semistable w N)
    (hb : Cut w M B) (hc : Cut w N C) :
    Correspondence w M N (pull X B C) B C (push X C B) where
  f := push X C
  g := pull X B
  fm := push_mono
  gm := pull_mono
  left _ := pull_push
  right _ := push_pull
  low := push_pull le_rfl le_push
  high := rfl
  fromA _ _ r hu := ((h.restrict r le_rfl).weight s t hu hc).2
  fromC _ l _ hv := ((h.restrict le_rfl l).weight s t hb hv).1
  dim U V l ij r := by
    have f := ranks_push l (ij.trans r)
    have g := ranks_push (l.trans ij) r
    rw [← sub_sub_sub_cancel_right _ _ (ranks C),← g,← f,sub_sub_sub_cancel_right]

end MapMod

end ThreePlane.Exchange.Obstruction
