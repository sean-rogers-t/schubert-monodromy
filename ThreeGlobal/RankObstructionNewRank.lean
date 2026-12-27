module

public import ThreeGlobal.RankObstructionNewProjection

/-!
# Exchanging two equal-dimensional intervals across a cut

After splitting the chosen two sections, replace the lower section
inside the cut by the upper one. The new cut has the same ranks.
The upper section is chosen in the kernel of the lower projection.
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

namespace Projection

def kerIn (X : VertexMaps a a L) (I : Subspaces a L) : Subspaces a L :=
  fun v => I v ⊓ (X v).mulVecLin.ker

def sectionOf (Y : VertexMaps a a L) : Subspaces a L :=
  fun v => (Y v).mulVecLin.range

def exchange (X Y : VertexMaps a a L) (I : Subspaces a L) : Subspaces a L :=
  kerIn X I ⊔ sectionOf Y

variable (p : Projection A B X) (q : Projection H R Y)

include p in
theorem lower_rank (ab : A ≤ B) (bi : B ≤ I) :
    ranks I = ranks B + ranks (kerIn X I) - ranks A := by
  have l : B ⊓ kerIn X I = A := by
    apply le_antisymm
    · intro v x hx
      have z : X v *ᵥ x = 0 := hx.2.2
      simpa only [z,mulVec_zero,sub_zero] using p.rest _ _ hx.1
    intro v x hx
    exact ⟨ab _ hx,(ab.trans bi) _ hx,p.kill _ _ hx⟩
  have h : B ⊔ kerIn X I = I := by
    apply le_antisymm (sup_le bi (fun _ => inf_le_left))
    intro v x hx
    refine Submodule.mem_sup.mpr ⟨_,p.land _ x,x-X v *ᵥ x,
      ⟨(I v).sub_mem hx (bi _ (p.land _ _)),?_⟩,add_sub_cancel _ _⟩
    change X v *ᵥ (x-X v *ᵥ x) = 0
    rw [mulVec_sub,p.idem,sub_self]
  have e := ranks_mod B (kerIn X I)
  rwa [l,h,← eq_sub_iff_add_eq] at e

include q in
theorem disjoint (le : T ≤ H) : T ⊓ sectionOf Y = ⊥ := by
  apply eq_bot_iff.mpr
  intro v x hx
  have e := q.kill v _ (le _ hx.1)
  obtain ⟨z,rfl⟩ := hx.2
  rwa [mulVecLin_apply,q.idem] at e

include q in
theorem upper_rank (hr : H ≤ R) : ranks R = ranks H + ranks (sectionOf Y) := by
  have h : H ⊔ sectionOf Y = R := by
    apply le_antisymm
    · refine sup_le hr ?_
      rintro v _ ⟨x,rfl⟩
      exact q.land _ _
    intro v x hx
    exact Submodule.mem_sup.mpr ⟨_,q.rest _ _ hx,_,⟨x,rfl⟩,sub_add_cancel _ _⟩
  have e := ranks_mod H (sectionOf Y)
  rwa [h,q.disjoint le_rfl,ranks_bottom,add_zero] at e

include p q in
theorem exchange_rank (ab : A ≤ B) (bi : B ≤ I) (ih : I ≤ H) (hr : H ≤ R)
    (eq : ranks B-ranks A = ranks R-ranks H) :
    ranks (exchange X Y I) = ranks I := by
  have e := ranks_mod (kerIn X I) (sectionOf Y)
  have le : kerIn X I ≤ H := le_trans (show kerIn X I ≤ I from fun _ => inf_le_left) ih
  rw [q.disjoint le,ranks_bottom,add_zero] at e
  rw [q.upper_rank hr,add_sub_cancel_left] at eq
  rw [exchange,e,← eq,p.lower_rank ab bi]
  abel

theorem exchange_kill (ortho : ∀ v x, X v *ᵥ (Y v *ᵥ x) = 0)
    (v x) (hx : x ∈ exchange X Y I v) : X v *ᵥ x = 0 := by
  obtain ⟨u,hu,_,⟨z,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
  rw [mulVec_add,show X v *ᵥ u = 0 from hu.2,mulVecLin_apply,ortho,add_zero]

include p q in
theorem exchange_keep (u : keeps M A) (v : keeps M B) (i : keeps M I) (l : keeps M H)
    (bi : B ≤ I) (ih : I ≤ H) : keeps (split Y (split X M)) (exchange X Y I) := by
  apply keeps_sup
  · intro e x hx
    rw [q.inside (p.carries u v l (bi.trans ih)) e x (ih _ hx.1)]
    refine ⟨p.carries u v i bi e x hx.1,?_⟩
    change X (armTarget e) *ᵥ (split X M e *ᵥ x) = 0
    rw [mulVec_mulVec,p.commutes e,← mulVec_mulVec,
      show X (armSource e) *ᵥ x = 0 from hx.2,mulVec_zero]
  rintro e _ ⟨x,rfl⟩
  exact ⟨split Y (split X M) e *ᵥ x,by rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,q.commutes e,← mulVec_mulVec]⟩

end Projection

end ThreePlane.Exchange.Obstruction
