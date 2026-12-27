module

public import ThreeGlobal.RankObstructionNewWindow

/-!
# General representations of simple intervals

Interpolation varies just one chosen interval. The ambient family can
remain algebraically independent while the chosen interval acquires
independent entries in the specified coordinates.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

variable {w : Weight ι n} {D : Set (VectorZ ι n)} {M : Family a L} {N : Family b L}
  {A B I J S T : Subspaces a L} {C E : Subspaces b L}


variable {K : Type} [Field K] [Algebra K L] {P : Family b L}

def Universal (K : Type) [Field K] [Algebra K L] (M : Family a L) (A B : Subspaces a L) : Prop :=
  ∃ (d : ArmVertex ι n → ℕ) (P : Family d L) (Y : VertexMaps d a L),
    AlgebraicIndependent K (values P) ∧ Represents P M A B Y

theorem Universal.up (s : Universal K M (I ⊓ J) I) : Universal K M J (I ⊔ J) := by
  obtain ⟨d,P,Y,c,h⟩ := s
  refine ⟨d,P,Y,c,h.mod.restrict le_rfl inf_le_right,
    fun _ _ => Submodule.mem_sup_left (h.land _ _),fun _ _ hx => h.inj _ _ ⟨h.land _ _,hx⟩,?_⟩
  intro v x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨t,ht⟩ := h.onto _ _ hy
  exact ⟨t,by rw [add_sub_right_comm]; exact (J _).add_mem ht.2 hz⟩

private theorem project_vertex {m : ℕ} (U V : Submodule L (Fin m → L)) :
    ∃ p : Matrix (Fin m) (Fin m) L,
      (∀ z, p *ᵥ z ∈ U) ∧ (∀ z ∈ U ⊔ V, z - p *ᵥ z ∈ V) := by
  obtain ⟨d,i,q,hi,_,kill,rest⟩ := split_vertex U V V inf_le_right
  refine ⟨i * q,fun z => by rw [← mulVec_mulVec]; exact hi _,?_⟩
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
  rw [← mulVec_mulVec,mulVec_add,kill _ hy,add_zero,add_sub_right_comm]
  exact V.add_mem (rest x hx) hy

theorem Universal.down (s : Universal K M J (I ⊔ J)) (u : keeps M I) (v : keeps M J) :
    Universal K M (I ⊓ J) I := by
  obtain ⟨d,P,Y,c,h⟩ := s
  choose p land eq using fun t => project_vertex (I t) (J t)
  let Z := fun t => p t * Y t
  have z (t x) : Z t *ᵥ x ∈ I t := by unfold Z; rw [← mulVec_mulVec]; exact land _ _
  have k (t x) : Y t *ᵥ x - Z t *ᵥ x ∈ J t := by
    unfold Z
    rw [← mulVec_mulVec]
    exact eq _ _ (h.land t x)
  refine ⟨d,P,Z,c,?_,z,?_,?_⟩
  · intro e x _
    refine ⟨(I _).sub_mem (z _ _) (u e _ (z _ _)),?_⟩
    have r := (J _).add_mem ((J _).sub_mem (h.mod e x Submodule.mem_top)
      (k _ (P e *ᵥ x))) (v e _ (k _ x))
    rw [mulVec_sub] at r
    rw [sub_sub_sub_cancel_left,sub_add_sub_cancel] at r
    exact r
  · intro t x hx
    apply h.inj t
    simpa only [sub_add_cancel] using (J _).add_mem (k t x) hx.2
  intro t x hx
  obtain ⟨r,hr⟩ := h.onto t x (Submodule.mem_sup_left hx)
  refine ⟨r,(I _).sub_mem hx (z _ _),?_⟩
  have q := (J t).add_mem hr (k t r)
  rw [sub_add_sub_cancel] at q
  exact q


theorem Piece.generalize [Fintype ι] (g : Piece M B A A P)
    (big : Cardinal.aleph0 ≤ Algebra.trdeg K L) (h : AlgebraicIndependent K (values M)) :
    ∃ W, Window A B W ∧ AlgebraicIndependent K (values (M + W)) ∧
      Universal K (M + W) A B := by
  obtain ⟨u,hu⟩ := fresh (Index b) big
  let Q : Family b L := fun e => Matrix.of fun i j => u ⟨e,i,j⟩
  let Z := Q - P
  obtain ⟨t,ht,hy⟩ := interpolate big h hu (values (g.perturb Z)) (values P)
  refine ⟨g.perturb (t • Z),g.supported _,?_,_,_,_,?_,(g.perturbed (t • Z)).represents⟩
  · rw [g.perturb_smul]
    exact ht
  exact hy

end ThreePlane.Exchange.Obstruction
