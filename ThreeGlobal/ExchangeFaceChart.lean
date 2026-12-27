module

public import ThreeGlobal.ExchangeBundle
public import ThreeGlobal.ExchangeIndex

/-!
# Coordinates for simultaneous transport on two consecutive subset sizes
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open Relation Letters Equiv
variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}

variable {b t d : VectorZ ι n} {X Y Z P : Fiber ar r}


namespace Way

variable [Fintype (Pool b P)]
open Bundle Wreath

theorem view_tracks (w : Way) :
    Tracks (partAction K b P) (poolAction K b P) (view w) := by
  classical
  cases w
  · exact tracks_lower
  intro g X u
  rw [view_upper,view_upper,Finset.mem_compl,Finset.mem_compl,tracks_lower g X u]

theorem move_subset (w : Way) (g : stabilizer K b P) {j : ℕ}
    {s : Subsets (Pool b P) j} {U : Part b P} (h : s.val ⊆ w.view U) :
    (subsetAction _ j (poolAction K b P g) s).val ⊆ w.view (partAction K b P g U) := by
  intro z hz
  obtain ⟨u,rfl⟩ := (poolAction K b P g).surjective z
  rw [subsetAction_apply,mem_subsetPerm,Equiv.symm_apply_apply] at hz
  exact (w.view_tracks g U u).mpr (h hz)

variable [Fintype ι] [CharZero K] [IsAlgClosed L]

theorem old_chart (w : Way) (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (iso : Isotropic r b) :
    Nonempty (Chart (action K ar r) (indexAction K ar r b) (index b P)
      (poolAction K b P) (subsetAction _ (w.size b P))) := by
  obtain ⟨e,he⟩ := w.coordinates (P := P) rect q m iso
  refine ⟨⟨index b,fun _ _ => rfl, fun y => (e.symm y).val,
    fun _ _ h => e.symm.injective (Subtype.ext h),?_,?_,?_⟩⟩
  · exact fun y => (index_eq.mpr (e.symm y).property).symm
  · intro X h
    let U : Part b P := ⟨X,index_eq.mp h.symm⟩
    exact ⟨e U, by rw [e.symm_apply_apply]⟩
  · intro g y
    change (partAction K b P g (e.symm y)).val = _
    apply congrArg Subtype.val
    symm
    apply e.symm_apply_eq.mpr
    apply Subtype.ext
    rw [he,(w.view_tracks (K := K)).map,← he,e.apply_symm_apply]
    rfl

theorem new_chart (w : Way) (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (iso : Isotropic r b) :
    Nonempty (Chart (action K ar (w.dimension r b)) (indexAction K ar r b) (index b P)
      (poolAction K b P) (subsetAction _ (w.size b P - 1))) := by
  obtain ⟨e,he⟩ := w.face_coordinates (P := P) rect q m iso
  obtain ⟨f,hf,nat⟩ := w.class_map q m iso
  refine ⟨⟨f,nat,fun y => (e.symm y).val,fun _ _ h => e.symm.injective (Subtype.ext h),
    fun y => (hf _ _).mpr (e.symm y).property,?_,?_⟩⟩
  · intro A h
    let C : w.Region b P := ⟨A,(hf _ _).mp h⟩
    exact ⟨e C,by rw [e.symm_apply_apply]⟩
  intro g y
  let B := e.symm (subsetAction _ _ (poolAction K b P g) y)
  have moves (U : Part b P) (h : w.inc b U.val (e.symm y).val) :
      w.inc b (partAction K b P g U).val B.val := by
    apply (he B _).mpr
    dsimp only [B]
    rw [e.apply_symm_apply]
    apply w.move_subset g
    simpa only [e.apply_symm_apply] using (he _ U).mp h
  obtain ⟨U,V,h,k⟩ := w.oriented_edge q m iso (e.symm y)
  have a := moves U (by rw [← k]; exact w.inc_cut h)
  have c := moves V (by rw [← k,w.cut_symm h]; exact w.inc_cut (Edge.symm h))
  obtain ⟨_,hb⟩ := w.linked q m a c (m.ne (Edge.transport h g.val))
  rw [← k,← w.cut_move g.val h]
  exact hb

end Way

end ThreePlane.Exchange
