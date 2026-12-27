module

public import ThreeGlobal.RankObstructionNewExchange

/-!
# Identifying the side containing the detected dimensions

A tested motion can pass across a modular diamond, by inserting a
projection on its source or target. This locates a detected interval
entirely on one side of a given cut.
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

variable {H R : Subspaces a L} {F : Family a L}

theorem project_along {m : ℕ} (U V : Submodule L (Fin m → L)) :
    ∃ P : Matrix (Fin m) (Fin m) L, (∀ x, P *ᵥ x ∈ U) ∧
      (∀ x ∈ V, P *ᵥ x = 0) ∧ (∀ x ∈ U ⊔ V, x - P *ᵥ x ∈ V) := by
  obtain ⟨d,i,q,hi,_,k,r⟩ := split_vertex U V V inf_le_right
  refine ⟨i*q,fun x => by rw [← mulVec_mulVec]; exact hi _,?_,?_⟩
  · intro x hx
    rw [← mulVec_mulVec,k _ hx,mulVec_zero]
  intro x hx
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  rw [← mulVec_mulVec,mulVec_add,k _ hv,add_zero,add_sub_right_comm]
  exact V.add_mem (r _ hu) hv

variable {d : Gradient w M}

theorem Gradient.Active.up (h : d.Active (I ⊓ J) I) (i : Cut w M I) :
    d.Active J (I ⊔ J) := by
  obtain ⟨W,k,ne⟩ := h
  choose p land kill rest using fun v => project_along (I v) (J v)
  let Z : Family a L := fun e => W e * p (armSource e)
  have l (e x) : Z e *ᵥ x ∈ I (armTarget e) := by
    rw [show Z e = _ from rfl,← mulVec_mulVec]
    exact k.2 _ _
  refine ⟨Z,⟨?_,fun e x => Submodule.mem_sup_left (l e x)⟩,?_⟩
  · intro e x hx
    rw [show Z e = _ from rfl,← mulVec_mulVec,kill _ _ hx,mulVec_zero]
  have e : Window I I (W-Z) := by
    refine ⟨?_,fun e x => ?_⟩
    · intro e x hx
      rw [Pi.sub_apply,sub_mulVec,show Z e = _ from rfl,← mulVec_mulVec,← mulVec_sub]
      exact k.1 e _ ⟨(I _).sub_mem hx (land _ _),rest _ _ (Submodule.mem_sup_left hx)⟩
    rw [Pi.sub_apply,sub_mulVec]
    exact (I _).sub_mem (k.2 _ _) (l _ _)
  have b := d.extension _ i _ e
  rw [map_sub,sub_eq_zero] at b
  exact b ▸ ne

theorem Gradient.Active.down (h : d.Active J (I ⊔ J)) (j : Cut w M J) :
    d.Active (I ⊓ J) I := by
  obtain ⟨W,k,ne⟩ := h
  choose p land kill rest using fun v => project_along (I v) (J v)
  let Z : Family a L := fun e => p (armTarget e) * W e
  have z (e x) (hx : x ∈ J (armSource e)) : Z e *ᵥ x = 0 := by
    rw [show Z e = _ from rfl,← mulVec_mulVec,k.1 e x hx,mulVec_zero]
  refine ⟨Z,⟨fun e x hx => z _ _ hx.2,?_⟩,?_⟩
  · intro e x
    rw [show Z e = _ from rfl,← mulVec_mulVec]
    exact land _ _
  have e : Window J J (W-Z) := by
    refine ⟨?_,fun e x => ?_⟩
    · intro e x hx
      rw [Pi.sub_apply,sub_mulVec,z _ _ hx,k.1 _ _ hx,sub_self]
    rw [Pi.sub_apply,sub_mulVec,show Z e = _ from rfl,← mulVec_mulVec]
    exact rest _ _ (k.2 _ _)
  have b := d.extension _ j _ e
  rw [map_sub,sub_eq_zero] at b
  exact b ▸ ne

theorem Gradient.locate (s : Semistable w M) (i : Cut w M I) {z : VectorZ ι n}
    (m : z ∈ d.marks) :
    ∃ A B, Cut w M A ∧ Cut w M B ∧ A ≤ B ∧ d.Active A B ∧ ranks B - ranks A = z ∧
      (B ≤ I ∨ I ≤ A) := by
  obtain ⟨U,V,g,k,rfl⟩ := m
  have e := s.sup g.low i
  have t := s.inf g.high e
  rcases g.cover _ t (le_inf g.lt.le le_sup_left) inf_le_left with a | b
  · refine ⟨U ⊔ I,V ⊔ (U ⊔ I),e,s.sup g.high e,le_sup_right,?_,?_,.inr le_sup_right⟩
    · exact (show d.Active (V ⊓ (U ⊔ I)) V by rwa [a]).up g.high
    have h := ranks_mod V (U ⊔ I)
    rw [a] at h
    rw [← sub_eq_of_eq_add h.symm]
    abel
  have le : V ≤ U ⊔ I := inf_eq_left.mp b
  have eq : (V ⊓ I) ⊔ U = V := by rw [modular_right I g.lt.le,sup_comm I,inf_eq_left.mpr le]
  refine ⟨(V ⊓ I) ⊓ U,V ⊓ I,s.inf (s.inf g.high i) g.low,s.inf g.high i,
    inf_le_left,?_,?_,.inl inf_le_right⟩
  · exact (show d.Active U ((V ⊓ I) ⊔ U) by rwa [eq]).down g.low
  have h := ranks_mod (V ⊓ I) U
  rw [eq] at h
  rw [← sub_eq_of_eq_add h.symm]
  abel

namespace Observation

variable (f : Observation d)

theorem upper (s : Semistable w M) (i : Cut w M I) (l : f.OnFirst (ranks I)) :
    Quiet w d.marks M I ⊤ := by
  intro H R ih _ z m
  obtain ⟨A,B,u,v,ab,a,e,h⟩ := Gradient.locate s i m
  rcases h with h|h
  · exact f.exclude_first u v z.low z.high ab h ih z.lt.le i.keep e l a
  obtain ⟨W,k,ne⟩ := a
  exact ne (f.detects_first l i.keep (k.weak h le_top))

theorem lower (s : Semistable w M) (i : Cut w M I) (l : f.OnLast (ranks I)) :
    Quiet w d.marks M ⊥ I := by
  intro A B _ bi z m
  obtain ⟨H,R,u,v,hr,a,e,h⟩ := Gradient.locate s i m
  rcases h with h|h
  · obtain ⟨W,k,ne⟩ := a
    exact ne (f.detects_last l i.keep (k.weak bot_le h))
  exact f.exclude_last z.low z.high u v z.lt.le bi h hr i.keep e.symm l a

end Observation

end ThreePlane.Exchange.Obstruction
