module

public import ThreeGlobal.RankObstructionConstant

/-!
# Constant representatives of intervals

Represent a subquotient by a family of matrices lifting an isomorphism
into the quotient. This formulation is preserved by transposition.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

variable {w : Weight ι n} {D : Set (VectorZ ι n)} {M : Family a L} {N : Family b L}
  {A B I J S T : Subspaces a L} {C E : Subspaces b L}

variable {K : Type} [Field K] [Algebra K L] {P : Family b L}

structure Represents (P : Family b L) (M : Family a L) (A B : Subspaces a L)
    (Y : VertexMaps b a L) : Prop where
  mod : MapMod P M ⊤ A Y
  land : ∀ v x, Y v *ᵥ x ∈ B v
  inj : ∀ v x, Y v *ᵥ x ∈ A v → x = 0
  onto : ∀ v x, x ∈ B v → ∃ z, x - Y v *ᵥ z ∈ A v

def Constant (K : Type) [Field K] [Algebra K L] (P : Family b L) : Prop :=
  ∀ i, values P i ∈ Set.range (algebraMap K L)

def Static (K : Type) [Field K] [Algebra K L] (M : Family a L) (A B : Subspaces a L) : Prop :=
  ∃ (d : ArmVertex ι n → ℕ) (P : Family d L) (Y : VertexMaps d a L),
    Constant K P ∧ Represents P M A B Y

theorem Represents.of_exact {Y : VertexMaps b a L} (h : MapMod P M ⊤ A Y)
    (l : MapMod.pull Y ⊤ A = ⊥) (r : MapMod.push Y A ⊤ = B) : Represents P M A B Y := by
  refine ⟨h,fun _ _ => r.le _ (MapMod.mem_push _ Submodule.mem_top),?_,?_⟩
  · intro v x hx
    exact l.le v ⟨Submodule.mem_top,hx⟩
  intro v x hx
  obtain ⟨u,hu,_,⟨z,_,rfl⟩,eq⟩ := Submodule.mem_sup.mp (r.ge v hx)
  exact ⟨z,by rw [← eq,mulVecLin_apply,add_sub_cancel_right]; exact hu⟩

theorem Represents.exact {Y : VertexMaps b a L} (h : Represents P M A B Y) (l : A ≤ B) :
    MapMod.pull Y ⊤ A = ⊥ ∧ MapMod.push Y A ⊤ = B := by
  refine ⟨eq_bot_iff.mpr (fun v x hx => h.inj _ _ hx.2),
    le_antisymm (MapMod.push_le l (fun _ _ _ => h.land _ _)) ?_⟩
  intro v x hx
  obtain ⟨z,hz⟩ := h.onto _ _ hx
  exact Submodule.mem_sup.mpr ⟨_,hz,_,⟨z,Submodule.mem_top,rfl⟩,sub_add_cancel _ _⟩

theorem Represents.rebased {Y : VertexMaps b a L} (h : Represents P M A B Y)
    (g : Frames b L) : Represents (rebase g P) M A B
      (fun v => Y v * ((g v)⁻¹).val) := by
  refine ⟨h.mod.precomp (rebase_inv_intertwines g P),?_,?_,?_⟩
  · intro v x
    rw [← mulVec_mulVec]
    exact h.land _ _
  · intro v x hx
    rw [← mulVec_mulVec] at hx
    simpa only [mulVec_mulVec,Units.mul_inv,one_mulVec,mulVec_zero] using
      congrArg (fun z => (g v).val *ᵥ z) (h.inj _ _ hx)
  intro v x hx
  obtain ⟨z,hz⟩ := h.onto _ _ hx
  refine ⟨(g v).val *ᵥ z,?_⟩
  rwa [← mulVec_mulVec,mulVec_mulVec z ((g v)⁻¹).val,Units.inv_mul,one_mulVec]

theorem static_of_defined {Y : VertexMaps b a L} (h : Represents P M A B Y)
    (e : Defined K P) : Static K M A B := by
  obtain ⟨g,hg⟩ := e
  exact ⟨_,_,_,hg,h.rebased g⟩

theorem Static.up (s : Static K M (I ⊓ J) I) : Static K M J (I ⊔ J) := by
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

theorem Static.down (s : Static K M J (I ⊔ J)) (u : keeps M I) (v : keeps M J) :
    Static K M (I ⊓ J) I := by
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

end ThreePlane.Exchange.Obstruction
