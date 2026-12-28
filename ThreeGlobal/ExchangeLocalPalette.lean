module

public import ThreeGlobal.ExchangeLocalOrdinal
public import ThreeGlobal.ExchangeLocalGeometry

/-! Transfer the intrinsic markers to actual, possibly nonconsecutive
distances. Numerical gaps between attained distances play no role. -/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

open Equiv
variable {G Ω : Type} [Group G] {π : G →* Perm Ω}
    {xs : List (ℕ × ℕ)} {k : ℕ} {d z : Ω → Ω → ℕ}
    {seen : ℕ → Bool} {label : ℕ → ℕ}

theorem OrderData.eq {r : ℕ} (o : OrderData d z k r) (x y u v) :
    d x y = d u v ↔ z x y = z u v := by
  have := o.same x y u v
  have := o.same u v x y
  omega

/-- Positions are zero-based. Numerical distances are positive. -/
theorem palette (a : Numbering π xs z) (o : OrderData d z k (offDiagonal xs))
    (hs : ∀ i, seen i = true ↔ ∃ x y, d x y = i+1) :
    ∃ w : ℕ → ℕ,
      (List.range k).filter seen = (List.range (offDiagonal xs)).map w ∧
      ∀ i < offDiagonal xs, ∃ x y, z x y = i+1 ∧ d x y = w i + 1 := by
  classical
  let : Nonempty Ω := a.tower.full.nonempty
  have witness (i : ℕ) : ∃ x y, i < offDiagonal xs → z x y = i+1 := by
    by_cases lt : i < offDiagonal xs
    · obtain ⟨x,y,e⟩ := o.attained i lt
      exact ⟨x,y,fun _ => e⟩
    exact ⟨Classical.arbitrary _,Classical.arbitrary _,fun h => (lt h).elim⟩
  choose X Y h using witness
  let w (i : ℕ) := d (X i) (Y i) - 1
  have hit (i) (lt : i < offDiagonal xs) : d (X i) (Y i) = w i+1 := by
    have hz := h i lt
    have z0 := (a.zero (X i) (Y i)).symm
    have d0 := o.zero (X i) (Y i)
    have nz : d (X i) (Y i) ≠ 0 := fun e => (Nat.succ_ne_zero i) (hz.symm.trans (z0.mp (d0.mp e)))
    exact (Nat.sub_add_cancel (Nat.pos_of_ne_zero nz)).symm
  refine ⟨w,?_,fun i hi => ⟨X i,Y i,h i hi,hit i hi⟩⟩
  have left : ((List.range k).filter seen).SortedLT := by
    rw [List.sortedLT_iff_pairwise]
    exact List.pairwise_lt_range.filter _
  have right : ((List.range (offDiagonal xs)).map w).SortedLT := by
    rw [List.sortedLT_iff_pairwise,List.pairwise_map]
    apply List.pairwise_lt_range.imp_of_mem
    intro i j hi hj lt
    rw [List.mem_range] at hi hj
    have le := (o.same (X i) (Y i) (X j) (Y j)).mpr (by rw [h i hi,h j hj]; omega)
    rw [hit i hi,hit j hj] at le
    omega
  apply left.eq_of_mem_iff right
  intro b
  rw [List.mem_filter,List.mem_range,hs,List.mem_map]
  constructor
  · rintro ⟨_,x,y,hb⟩
    have nz : z x y ≠ 0 := fun e => by
      have := (o.zero x y).mpr ((a.zero x y).mp e)
      omega
    have hi : z x y - 1 < offDiagonal xs := by have := a.bound x y; omega
    refine ⟨_,List.mem_range.mpr hi,?_⟩
    have he := (o.eq (X _) (Y _) x y).mpr
      ((h _ hi).trans (Nat.sub_add_cancel (Nat.pos_of_ne_zero nz)))
    rw [hit _ hi,hb] at he
    omega
  rintro ⟨i,hi,rfl⟩
  rw [List.mem_range] at hi
  exact ⟨(hit i hi).symm.trans_le (o.bound _ _),X i,Y i,hit i hi⟩

theorem sample (a : Numbering π xs z) (o : OrderData d z k (offDiagonal xs))
    (hs : ∀ i, seen i = true ↔ ∃ x y, d x y = i+1)
    (hl : ∀ i v, Marks d (i+1) v → label i = v) :
    ((List.range k).filter seen).map label = code xs := by
  obtain ⟨w,hw,hit⟩ := palette a o hs
  rw [hw,List.map_map]
  apply List.ext_getElem
  · rw [List.length_map,List.length_range,length a]
  intro i hi hi'
  rw [List.length_map,List.length_range] at hi
  rw [List.getElem_map,List.getElem_range,Function.comp_apply]
  obtain ⟨x,y,hz,hd⟩ := hit i hi
  have h := marks a i hi
  rw [List.getElem?_eq_getElem hi',Option.getD_some] at h
  refine hl _ _ (project (Function.surjective_id (α := Ω)) ?_ ?_ h)
  · intro p q
    rw [← hd,← hz,o.same]
    rfl
  intro p q
  rw [← hd,← hz,o.eq]
  rfl

end ThreePlane.Exchange.Wreath.Local
