module

public import ThreeGlobal.RankObstructionNewGradient

/-!
# Additivity of the differential over a cut

Apply a field derivation in bases following the endpoints and a chosen
intermediate cut. The resulting block motion splits as two motions.
Changing the auxiliary bases changes the answer by an orbit motion
and terms on which both diagonal restrictions vanish.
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

def follow (D : Derivation K L L) (M : Family a L) (X : VertexMaps a a L) : Family a L :=
  fun e => (M e).map D - delta M M X e

def Tangent (D : Derivation K L L) (M : Family a L) (A B : Subspaces a L)
    (W : Family a L) : Prop :=
  Window A B W ∧ ∃ X : VertexMaps a a L, (∀ v, Along D (X v) (A v)) ∧
    (∀ v, Along D (X v) (B v)) ∧
    ∀ e x, x ∈ B (armSource e) → (follow D M X - W) e *ᵥ x ∈ A (armTarget e)

variable {D' : Derivation K L L}

theorem Restricts.delta_mem (h : Restricts B A X) (u : keeps M A) (v : keeps M B) (e x)
    (hx : x ∈ B (armSource e)) : delta M M X e *ᵥ x ∈ A (armTarget e) := by
  rw [delta_apply,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec]
  exact (A _).sub_mem (h _ _ (v e _ hx)) (u e _ (h _ _ hx))

theorem follows (u : keeps M A) (h : ∀ v, Along D' (X v) (A v)) :
    keeps (follow D' M X) A := fun e => arrow_velocity (h _) (h _) (u e)

theorem same_motion (u : ∀ v, Along D' (X v) (A v))
    (v : ∀ v, Along D' (Y v) (A v)) : Restricts A A (X-Y) := by
  intro t x hx
  have h := (A t).sub_mem (v t _ hx) (u t _ hx)
  rwa [sub_sub_sub_cancel_left,← sub_mulVec] at h

theorem Gradient.agree (d : Gradient w M) (ab : A ≤ B) (u : Cut w M A) (v : Cut w M B)
    (g : Tangent D' M A B W) (k : Tangent D' M A B Z) : d.test W = d.test Z := by
  obtain ⟨gw,X,ax,bx,g⟩ := g
  obtain ⟨kw,Y,ay,by',k⟩ := k
  obtain ⟨T,tl,t⟩ := restrict_change ab (same_motion ax ay) (same_motion bx by')
  have h : ∀ e x, x ∈ B (armSource e) →
      ((Z-W)-delta M M T) e *ᵥ x ∈ A (armTarget e) := by
    intro e x hx
    have r := (A _).add_mem ((A _).sub_mem (g e x hx) (k e x hx))
      (t.delta_mem u.keep v.keep e x hx)
    simp only [map_sub,Pi.sub_apply,follow,sub_mulVec] at r ⊢
    convert r using 1
    abel
  have e := d.kills ab u v ((kw.sub gw).sub (tl.orbit u.keep v.keep)) h
  rw [map_sub,map_sub,d.orbit,sub_zero,sub_eq_zero] at e
  exact e.symm

theorem tangent_split (D' : Derivation K L L) (u : keeps M A) (v : keeps M B)
    (i : keeps M I) (l : A ≤ I) (r : I ≤ B) :
    ∃ W Z, Tangent D' M A B (W+Z) ∧ Tangent D' M A I W ∧ Tangent D' M I B Z := by
  choose X bx ix ax using fun t => triple_velocity D' (B t) (I t) (A t) ((l.trans r) t)
  let T := follow D' M X
  have ti := follows i ix
  obtain ⟨Y,wy,h⟩ := restrict_arrow (l.trans r) (follows u ax) (follows v bx)
  choose p land fix using fun t => matrix_projection (I t)
  let W : Family a L := fun e => p (armTarget e) * Y e
  have yi (e x) (hx : x ∈ I (armSource e)) : Y e *ᵥ x ∈ I (armTarget e) := by
    have k := (I _).sub_mem (ti e _ hx) (l _ (h e x (r _ hx)))
    rwa [Pi.sub_apply,sub_mulVec,sub_sub_cancel] at k
  have z (e x) (hx : x ∈ I (armSource e)) : W e *ᵥ x = Y e *ᵥ x := by
    rw [show W e = _ from rfl,← mulVec_mulVec,fix _ _ (yi e _ hx)]
  have w (e x) : W e *ᵥ x ∈ I (armTarget e) := by
    rw [show W e = _ from rfl,← mulVec_mulVec]
    exact land _ _
  refine ⟨W,Y-W,by rw [add_sub_cancel]; exact ⟨wy,X,ax,bx,h⟩,
    ⟨⟨fun e x hx => (z e x (l _ hx)).trans (wy.1 e x hx),w⟩,X,ax,ix,?_⟩,
    ⟨⟨?_,?_⟩,X,ix,bx,?_⟩⟩
  · intro e x hx
    rw [Pi.sub_apply,sub_mulVec,z e x hx,← sub_mulVec]
    exact h e x (r _ hx)
  · intro e x hx
    rw [Pi.sub_apply,sub_mulVec,z e x hx,sub_self]
  · intro e x
    rw [Pi.sub_apply,sub_mulVec]
    exact (B _).sub_mem (wy.2 e x) (r _ (w e x))
  intro e x hx
  rw [sub_sub_eq_add_sub,add_sub_right_comm,Pi.add_apply,add_mulVec]
  exact (I _).add_mem (l _ (h e x hx)) (w e x)

end ThreePlane.Exchange.Obstruction
