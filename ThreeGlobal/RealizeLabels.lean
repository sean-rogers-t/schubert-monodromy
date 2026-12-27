module

public import ThreeGlobal.RealizePackGeometry

/-!
# The outside labels at every subset level
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Realize

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Place ThreePlane.Bridge MvPolynomial

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K L]
  {d n k m : ℕ}

namespace Spread

open Letters ThreePlane.Pair

variable {N j : ℕ} {x : Raw N → E} {w : Aux n N → E} {z : Address ι n N → E}
  {y : ShortValues L ι n N j} {G : Fin 4 → Space L n N}
  [Algebra K E] [Algebra E L] [IsScalarTower K E L]

abbrev overFrame (L : Type) [Field L] [Algebra E L] (c : SquareFrame K x) :=
  cellFrame (cellOver L (mapped L (coords c.y)))

abbrev embedding (L : Type) [Field L] [Algebra E L] [Algebra K L] [IsScalarTower K E L]
    (c : SquareFrame K x) := (IsScalarTower.toAlgHom K E L).comp c.f

omit [Algebra K L] [IsScalarTower K E L] in
theorem overFrame_mid (c : SquareFrame K x) (i) :
    flag (overFrame L c i) N = (P (mapped L x) i).mulVecLin.range := by
  rw [overFrame,mapped,flag_over,c.flags i N (by omega),← range_over]
  rfl

theorem overFrame_equiv [IsAlgClosed L] [CharZero K] (c : SquareFrame K x) (hj : j ≤ N) :
    ∃ v : Four.Sol K N j ≃ ↥(solutions (overFrame L c) (Four.parts N j) (Four.width N j)),
      ∀ P, (v P).val = fieldImage (embedding L c) P.val := by
  apply flag_equiv (Four.shape hj) _ (chart_over c.chart)
  intro i l r
  rw [cell_image,c.columns]
  rfl

def label (c : SquareFrame K x) (w : Aux n N → E) (e : Four.Family K N)
    (j : ℕ) (hj : j ≤ N) (S : Subsets (Fin N) j) : Space E n N :=
  (fieldImage c.f ((e j hj).symm S).val).map (U w).mulVecLin

def labelOver (L : Type) [Field L] [Algebra E L] (c : SquareFrame K x) (w : Aux n N → E)
    (e : Four.Family K N) (j : ℕ) (hj : j ≤ N) (S : Subsets (Fin N) j) : Space L n N :=
  planeOver (algebraMap E L) (label c w e j hj S)

theorem labelOver_eq (c : SquareFrame K x) (e : Four.Family K N)
    (hj : j ≤ N) (S : Subsets (Fin N) j) :
    labelOver L c w e j hj S =
      (fieldImage (embedding L c) ((e j hj).symm S).val).map (U (mapped L w)).mulVecLin := by
  rw [labelOver,label,plane_map]
  have h : planeOver (algebraMap E L) (fieldImage c.f ((e j hj).symm S).val) =
      fieldImage (embedding L c) ((e j hj).symm S).val :=
    (extend_comp (algebraMap E L) c.f.toRingHom _).symm
  rw [h]
  rfl

variable {e : Four.Family K N}

theorem mapped_free {I : Type} {a : I → E} (h : AlgebraicIndependent K a) :
    AlgebraicIndependent K (mapped L a) :=
  h.map (f := IsScalarTower.toAlgHom K E L) (algebraMap E L).injective.injOn

theorem label_incidence (c : SquareFrame K x) (hw : AlgebraicIndependent K w)
    (he : Four.Compatible e) (j : ℕ) (hj : j ≤ N) (k : ℕ) (hk : k ≤ N) (S T) :
    labelOver L c w e j hj S ≤ labelOver L c w e k hk T ↔ S.val ⊆ T.val := by
  rw [labelOver_eq,labelOver_eq,Submodule.map_le_map_iff_of_injective (inj_U (mapped_free hw)),
    Four.image_le_iff,he.incidence j k hj hk,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem label_surj [IsAlgClosed L] [CharZero K] (c : SquareFrame K x) (e : Four.Family K N)
    (hx : AlgebraicIndependent K x) (hw : AlgebraicIndependent K w) (j) (hj : j ≤ N) (T) :
    Outside (planes (mapped L x) (mapped L w)) j T ↔ ∃ S, labelOver L c w e j hj S = T := by
  obtain ⟨v,hv⟩ := overFrame_equiv (L := L) c hj
  obtain ⟨_,_,_,hs⟩ := geometry (mapped_free hx) (mapped_free hw) hj (overFrame_mid (L := L) c)
  rw [hs]
  constructor
  · rintro ⟨Q,rfl⟩
    obtain ⟨P,rfl⟩ := v.surjective Q
    exact ⟨e j hj P,by rw [labelOver_eq,Equiv.symm_apply_apply,hv]⟩
  rintro ⟨S,rfl⟩
  exact ⟨v ((e j hj).symm S),by rw [hv,labelOver_eq]⟩


end Spread
end ThreePlane.Exchange.Realize
