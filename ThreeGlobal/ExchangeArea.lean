module

public import ThreeGlobal.ExchangeRegion

/-!
# Counting the auxiliary problem by regions

Pair an old solution with any new solution in the same connected
component. Both projections have constant fiber size. No choice of a
global ordering of components or even of their letters is required.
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

theorem path_iff (g : fixing K ar) :
    Path b (action K ar r g X) (action K ar r g Y) ↔ Path b X Y := by
  refine ⟨fun h => ?_,path_move g⟩
  have k := path_move g⁻¹ h
  rwa [map_inv,Perm.inv_def,Equiv.symm_apply_apply,Equiv.symm_apply_apply] at k

theorem belongs_move (w : Way) (g : fixing K ar) (A : w.Faces ar r b) :
    w.belongs b (action K ar r g X) (action K ar (w.dimension r b) g A) ↔
      w.belongs b X A := by
  constructor
  · rintro ⟨⟨Y,h⟩,e⟩
    obtain ⟨Z,rfl⟩ := (action K ar r g).surjective Y
    exact ⟨⟨Z,(path_iff g).mp h⟩,(w.inc_move g A Z).mp e⟩
  · rintro ⟨Y,e⟩
    exact ⟨⟨_,path_move g Y.property⟩,(w.inc_move g A _).mpr e⟩

abbrev Clump (w : Way) (b : VectorZ ι n) (A : w.Faces ar r b) :=
  {X : Fiber ar r // w.belongs b X A}

def flip (w : Way) (b : VectorZ ι n) (ar : ι → Arrows n L) (r : VectorZ ι n) :
    (Σ X : Fiber ar r, w.Region b X) ≃ (Σ A : w.Faces ar r b, w.Clump b A) where
  toFun u := ⟨u.2.val,u.1,u.2.property⟩
  invFun v := ⟨v.2.val,v.1,v.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype ι] [CharZero K] [IsAlgClosed L]

theorem clump_equiv (w : Way) (q : Problem K ar r) (m : Minimum ar r b)
    (iso : Isotropic r b) (P : Fiber ar r) (A : w.Faces ar r b) :
    Nonempty (Part b P ≃ w.Clump b A) := by
  obtain ⟨X,Y,e,rfl⟩ := w.occurs q m iso A
  obtain ⟨g,hg⟩ := q.orbit P X
  refine ⟨(action K ar r g).subtypeEquiv ?_⟩
  intro U
  change Path b P U ↔ w.belongs b (action K ar r g U) (w.cut e)
  rw [← path_iff g,hg]
  exact ⟨fun l => ⟨⟨X,path_symm l⟩,w.inc_cut e⟩,
    fun h => path_symm (w.unique_part q m h (w.inc_cut e))⟩

theorem region_equiv (w : Way) (q : Problem K ar r) (P X : Fiber ar r) :
    Nonempty (w.Region b P ≃ w.Region b X) := by
  obtain ⟨g,rfl⟩ := q.orbit P X
  exact ⟨(action K ar (w.dimension r b) g).subtypeEquiv
    (fun A => (w.belongs_move (X := P) g A).symm)⟩

theorem count (w : Way) (q : Problem K ar r) (m : Minimum ar r b)
    (iso : Isotropic r b) (P : Fiber ar r) :
    Nat.card (Fiber ar r) * Nat.card (w.Region b P) =
    Nat.card (w.Faces ar r b) * Nat.card (Part b P) := by
  let l : (Σ _ : Fiber ar r, w.Region b P) ≃ (Σ X : Fiber ar r, w.Region b X) :=
    Equiv.sigmaCongrRight (fun X => (w.region_equiv q P X).some)
  let k : (Σ _ : w.Faces ar r b, Part b P) ≃ (Σ A : w.Faces ar r b, w.Clump b A) :=
    Equiv.sigmaCongrRight (fun A => (w.clump_equiv q m iso P A).some)
  have h := Nat.card_congr (((((Equiv.sigmaEquivProd _ _).symm.trans l).trans
    (w.flip b ar r)).trans k.symm).trans (Equiv.sigmaEquivProd _ _))
  simpa only [Nat.card_prod] using h

variable [Fintype (Pool b P)]

theorem binomial_count (w : Way) (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (iso : Isotropic r b) :
    let N := Fintype.card (Pool b P)
    let j := w.size b P
    Nat.card (Fiber ar r) * N.choose (j-1) = Nat.card (w.Faces ar r b) * N.choose j := by
  obtain ⟨φ,_⟩ := w.coordinates (P := P) rect q m iso
  obtain ⟨ψ,_⟩ := w.face_coordinates (P := P) rect q m iso
  have e := w.count q m iso P
  have hc (i : ℕ) : Nat.card (Subsets (Pool b P) i) = (Fintype.card (Pool b P)).choose i :=
    Nat.card_eq_fintype_card.trans (Fintype.card_finset_len i)
  rw [Nat.card_congr φ,Nat.card_congr ψ,hc,hc] at e
  exact e

theorem degree (w : Way) (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (iso : Isotropic r b) :
    let N := Fintype.card (Pool b P)
    let j := w.size b P
    Nat.card (w.Faces ar r b) * (N-j+1) = Nat.card (Fiber ar r) * j := by
  let N := Fintype.card (Pool b P)
  let j := w.size b P
  obtain ⟨l,h⟩ := w.size_bounds (P := P) rect q m
  have hn : 1 ≤ j := l
  have hj : j < N := h
  have t := w.binomial_count (P := P) rect q m iso
  have hm := Nat.choose_succ_right_eq N (j-1)
  rw [Nat.sub_add_cancel hn, show N - (j-1) = N-j+1 by omega] at hm
  apply Nat.mul_right_cancel (Nat.choose_pos (show j - 1 ≤ N by omega))
  change Nat.card (w.Faces ar r b) * (N-j+1) * N.choose (j-1) =
    Nat.card (Fiber ar r) * j * N.choose (j-1)
  rw [Nat.mul_right_comm, Nat.mul_assoc, ← hm, ← Nat.mul_assoc,
    Nat.mul_right_comm (Nat.card (Fiber ar r)), t]

end Way

end ThreePlane.Exchange
