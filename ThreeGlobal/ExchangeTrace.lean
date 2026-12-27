module

public import ThreeGlobal.ExchangeView

/-!
# The face of a Johnson edge

Inside a component a lower (or upper) cut corresponds to deleting a
letter. A solution is incident to that cut exactly when it contains the
remaining letters in the chosen orientation.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open Relation Letters Equiv
variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}

variable {b t d : VectorZ ι n} {X Y Z P : Fiber ar r}


theorem replace_of_erase {Λ : Type} [DecidableEq Λ] {S T : Finset Λ} {u : Λ}
    (hu : u ∈ S) (eq : S.card = T.card) (ne : S ≠ T) (h : S.erase u ⊆ T) :
    ∃ v ∉ S, Replace S T u v := by
  obtain ⟨v,hv,k⟩ := Finset.not_subset.mp (show ¬T ⊆ S from fun l =>
    ne (Finset.eq_of_subset_of_card_le l eq.le).symm)
  have he : insert v (S.erase u) = T := by
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hv h)
    rw [Finset.card_insert_of_notMem (fun hv => k (Finset.mem_of_mem_erase hv)),
      Finset.card_erase_of_mem hu]
    omega
  exact ⟨v,k,fun x => by rw [← he, Finset.mem_insert, Finset.mem_erase]⟩

namespace Way

variable {w : Way} [Fintype (Pool b P)] {U V W : Part b P} {u v : Pool b P}

open scoped Classical in
def trace (w : Way) (e : Near U V) : Finset (Pool b P) :=
  (w.view U).erase (w.removed e)

variable [Fintype ι] [CharZero K] [IsAlgClosed L]

theorem trace_size (w : Way) (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (e : Near U V) : (w.trace e).card = w.size b P - 1 := by
  classical
  rw [trace,Finset.card_erase_of_mem (w.exchange rect q m e).1,w.view_size rect q m]

theorem trace_mem (w : Way) (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (e : Near U V) (x : Pool b P) :
    x ∈ w.trace e ↔ x ∈ w.view U ∧ x ∈ w.view V := by
  classical
  obtain ⟨_,h,rp⟩ := w.exchange rect q m e
  rw [trace,Finset.mem_erase,rp x]
  constructor
  · exact fun h => ⟨h.2,Or.inr h⟩
  rintro ⟨mem,eq|ht⟩
  · exact (h (eq ▸ mem)).elim
  exact ht

omit [Fintype (Pool b P)] [IsAlgClosed L] in
theorem tag_congr (w : Way) (q : Problem K ar r) (iso : Isotropic r b)
    (e : Near U V) (f : Near U W) (eq : w.cut e = w.cut f) :
    w.removed e = w.removed f := by
  apply Subtype.ext
  rw [removed_val,removed_val]
  exact (w.cut_iff q iso e f).mp eq

theorem trace_in (w : Way) (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (iso : Isotropic r b) (e : Near U V) (W : Part b P) :
    w.inc b W.val (w.cut e) ↔ w.trace e ⊆ w.view W := by
  classical
  constructor
  · intro hw
    by_cases h : U = W
    · rw [← h]; exact Finset.erase_subset _ _
    obtain ⟨f,eq⟩ := w.linked q m (w.inc_cut e) hw (fun a => h (Subtype.ext a))
    have he := w.tag_congr q iso e (show Near U W from f) eq.symm
    intro x hx
    apply ((w.trace_mem rect q m (show Near U W from f) x).mp _).2
    rwa [trace,← he]
  intro hw
  by_cases h : U = W
  · rw [← h]; exact w.inc_cut e
  have ne := (w.separates rect q m iso).ne h
  have sz := (w.view_size rect q m U).trans (w.view_size rect q m W).symm
  have hu := (w.exchange rect q m e).1
  obtain ⟨v,hv,rp⟩ := replace_of_erase hu sz ne hw
  obtain ⟨D,ed,rep⟩ := w.lift rect q m iso U _ hu v hv
  obtain rfl := w.separates rect q m iso (rp.unique rep)
  have hd : w.removed ed = w.removed e := by
    by_contra he
    have mem : w.removed ed ∈ w.view W :=
      (rp _).mpr (Or.inr ⟨he,(w.exchange rect q m ed).1⟩)
    obtain ⟨lo,up,mv⟩ := w.exchange rect q m ed
    rcases (mv _).mp mem with k|⟨no,_⟩
    · exact up (k ▸ lo)
    exact no rfl
  have eq : w.cut ed = w.cut e := by
    apply (w.cut_iff q iso ed e).mpr
    rw [← w.removed_val ed, ← w.removed_val e, hd]
  rw [← eq,w.cut_symm ed]
  exact w.inc_cut (Edge.symm ed)

end Way

end ThreePlane.Exchange
