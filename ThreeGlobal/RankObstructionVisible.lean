module

public import ThreeGlobal.RankObstructionTransfer
public import ThreeGlobal.RankObstructionImage
public import ThreeGlobal.RankObstructionBlocks

/-!
# Morphisms after changing constants-preserving embeddings

A nonzero map between two sums of conjugates gives a nonzero map
between one pair of conjugates. Only the target needs to be moved.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

variable {K : Type} [Field K] [Algebra K L]
  {M : Family a L} {N : Family b L} {P : Family c L}

def Visible (K : Type) [Field K] [Algebra K L] (M : Family a L) (N : Family b L) : Prop :=
  ∃ (σ : L ≃ₐ[K] L) (X : VertexMaps a b L), Intertwines M (twist σ N) X ∧ X ≠ 0

theorem Visible.from_image (e : Image M P) (h : Visible K P N) : Visible K M N := by
  obtain ⟨σ,X,hx,ne⟩ := h
  exact ⟨σ,_,hx.comp e.proj, fun z => ne (e.proj_cancel z)⟩

theorem Visible.into_image (e : Image M P) (h : Visible K N P) : Visible K N M := by
  obtain ⟨σ,X,hx,ne⟩ := h
  refine ⟨σ,_,(e.inc.twisted σ).comp hx,fun z => ?_⟩
  apply ne
  funext v
  have left : (e.l v).map σ * (e.i v).map σ = 1 := by
    rw [← Matrix.map_mul,e.left,Matrix.map_one σ (map_zero σ) (map_one σ)]
  have eq : (e.i v).map σ * X v = 0 := congrFun z v
  simpa only [← Matrix.mul_assoc,left,Matrix.one_mul,Matrix.mul_zero,Pi.zero_apply] using
    congrArg (fun A => (e.l v).map σ * A) eq

private def baseImage (g : Frames a L) (M : Family a L) : Image M (rebase g M) where
  i v := ((g v)⁻¹).val
  q v := (g v).val
  l v := (g v).val
  r v := ((g v)⁻¹).val
  inc := rebase_inv_intertwines g M
  proj := rebase_intertwines g M
  left _ := Units.mul_inv _
  right _ := Units.mul_inv _

theorem Visible.of_rebased {g : Frames a L} {h : Frames b L}
    (v : Visible K (rebase g M) (rebase h N)) : Visible K M N :=
  (v.from_image (baseImage _ _)).into_image (baseImage _ _)

theorem Visible.of_twisted {σ τ : L ≃ₐ[K] L}
    (v : Visible K (twist σ M) (twist τ N)) : Visible K M N := by
  obtain ⟨θ,X,hx,ne⟩ := v
  have he := hx.twisted σ.symm
  rw [untwist,twist_trans,twist_trans] at he
  exact ⟨_,_,he,twistMap_ne _ ne⟩

theorem visible_general [IsAlgClosed L] [Fintype ι]
    {M N : Family a L} (ha : Live a) (p : General K M) (q : General K N) :
    Visible K M N := by
  obtain ⟨g,hg⟩ := p
  obtain ⟨h,hh⟩ := q
  obtain ⟨σ,e⟩ := match_families hh hg
  refine Visible.of_rebased (g := g) (h := h) ⟨σ,1,?_,ha.one_ne_zero⟩
  rw [e]
  exact Intertwines.id _

theorem visible_of_equal_dims [IsAlgClosed L] [Fintype ι]
    (eq : a = b) (ha : Live a) (p : General K M) (q : General K N) : Visible K M N := by
  subst b
  exact visible_general ha p q

variable {m k : ℕ}

private theorem twist_many (σ : L ≃ₐ[K] L) (M : Fin m → Family a L) :
    twist σ (many M) = many (fun i => twist σ (M i)) := by
  funext e
  apply block_ext (r := a (armTarget e)) (s := a (armSource e)) (m := m) (k := m)
  intro i j
  dsimp only [twist,many,multiple]
  rw [block_map,block_stack,block_stack]
  split
  · rfl
  exact Matrix.map_zero _ (map_zero σ)

theorem Visible.summand {U : Fin m → Family a L} {V : Fin k → Family b L}
    (h : Visible K (many U) (many V)) :
    ∃ i j, Visible K (U i) (V j) := by
  obtain ⟨σ,X,hx,ne⟩ := h
  rw [twist_many] at hx
  obtain ⟨j,i,hn⟩ := some_piece ne
  exact ⟨i,j,σ,_,many_intertwines hx j i,hn⟩

end ThreePlane.Exchange.Obstruction
