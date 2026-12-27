module

public import ThreeGlobal.RankObstructionSpecialize

/-!
# Splitting a constant interval through any attainable dimension
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

variable {w : Weight ι n} {D : Set (VectorZ ι n)} {M : Family a L} {N : Family b L}
  {A B I J S T : Subspaces a L} {C E : Subspaces b L}

variable {K : Type} [Field K] [Algebra K L] {P : Family b L}

theorem Represents.rank {Y : VertexMaps b a L} (h : Represents P M A B Y) (l : A ≤ B) :
    ranks B - ranks A = asInt b := by
  obtain ⟨i,j⟩ := h.exact l
  have e := MapMod.ranks_eq Y ⊤ A
  rw [i,j,ranks_bottom,sub_zero] at e
  rw [← e]
  funext v
  simp [Block.ranks,asInt]

theorem Represents.split {a' : ArmVertex ι n → ℕ} {Y : VertexMaps b a L} (h : Represents P M A B Y) (l : A ≤ B)
    (d : Decomposition P c a') :
    ∃ U, A ≤ U ∧ U ≤ B ∧
    Represents d.sub M A U (fun v => Y v * d.i v) ∧
    Represents d.quot M U B (fun v => Y v * d.j v) := by
  let Z := fun v => Y v * d.i v
  let U := MapMod.push Z A ⊤
  have au : A ≤ U := MapMod.le_push
  have ub : U ≤ B := MapMod.push_le l (by
    intro v x _
    unfold Z
    rw [← mulVec_mulVec]
    exact h.land _ _)
  have zi (v z) : Y v *ᵥ (d.i v *ᵥ z) ∈ U v := by
    rw [mulVec_mulVec]
    exact MapMod.mem_push (X := Z) _ Submodule.mem_top
  have m : Represents d.sub M A U Z := by
    refine Represents.of_exact (h.mod.precomp d.inc) ?_ rfl
    refine eq_bot_iff.mpr ?_
    intro v x hx
    have e : Z v *ᵥ x ∈ A v := hx.2
    unfold Z at e
    rw [← mulVec_mulVec] at e
    exact d.inj _ _ (h.inj _ _ e)
  refine ⟨U,au,ub,m,?_,?_,?_,?_⟩
  · intro t x _
    obtain ⟨z,hz⟩ := d.rem t x
    rw [← mulVec_mulVec,← mulVec_mulVec]
    have r := (U _).add_mem (zi _ z) (au _ (h.mod t (d.j _ *ᵥ x) Submodule.mem_top))
    rw [← hz,mulVec_sub,sub_add_sub_cancel] at r
    exact r
  · intro v z
    rw [← mulVec_mulVec]
    exact h.land _ _
  · intro v x hx
    obtain ⟨z,hz⟩ := m.onto v _ hx
    unfold Z at hz
    rw [← mulVec_mulVec,← mulVec_mulVec,← mulVec_sub] at hz
    have e := congrArg (fun w => d.q v *ᵥ w) (h.inj _ _ hz)
    simpa only [mulVec_sub,mulVec_mulVec,d.second,d.zero,one_mulVec,zero_mulVec,sub_zero,
      mulVec_zero] using e
  intro v x hx
  obtain ⟨z,hz⟩ := h.onto v x hx
  refine ⟨d.q v *ᵥ z,?_⟩
  have r := (U v).add_mem (au v hz) (zi v (d.p v *ᵥ z))
  rw [eq_sub_of_add_eq (d.complementary v z),mulVec_sub,sub_add_sub_cancel] at r
  rwa [← mulVec_mulVec]

theorem Static.split [Fintype ι] [IsAlgClosed K]
    (s : Static K M A B) (ca : Cut w M A) (cu : Cut w M I) (l : A ≤ I) (r : I ≤ B) :
    ∃ U, A ≤ U ∧ U ≤ B ∧ Cut w M U ∧ ranks U = ranks I ∧ Static K M A U ∧ Static K M U B := by
  obtain ⟨d,P,Y,c,h⟩ := s
  have u : keeps P (MapMod.pull Y ⊤ I) :=
    (h.mod.restrict le_rfl l).keep_pull (keeps_top P) cu.keep
  obtain ⟨a,b,t,e⟩ := decompose u
  obtain ⟨t,hx,hy⟩ := t.constant c
  obtain ⟨U,au,ub,x,y⟩ := h.split (l.trans r) t
  have hk := x.mod.keep_push (keeps_top _) ca.keep
  rw [(x.exact au).2] at hk
  have ei := MapMod.ranks_eq Y ⊤ I
  have ep : MapMod.push Y I ⊤ = B := by
    have er := (h.exact (l.trans r)).2
    have i : MapMod.push Y I ⊤ = I ⊔ MapMod.push Y A ⊤ := by
      funext v
      exact (sup_assoc (I v) (A v) _).symm.trans (by rw [sup_eq_left.mpr (l v)]; rfl) |>.symm
    rw [i,er,sup_eq_right.mpr r]
  rw [ep] at ei
  have ej := MapMod.ranks_eq Y ⊤ A
  obtain ⟨ha,hb⟩ := h.exact (l.trans r)
  rw [ha,hb,ranks_bottom,sub_zero] at ej
  have er := x.rank au
  rw [e] at er
  have eq : ranks U = ranks I := by
    rw [← sub_add_cancel (ranks U) (ranks A),er,← sub_sub_cancel (ranks (⊤ : Subspaces d L))
      (ranks (MapMod.pull Y ⊤ I)),ei,ej]
    abel
  exact ⟨U,au,ub,⟨hk,by rw [eq,cu.zero]⟩,eq,⟨_,_,_,hx,x⟩,⟨_,_,_,hy,y⟩⟩

end ThreePlane.Exchange.Obstruction
