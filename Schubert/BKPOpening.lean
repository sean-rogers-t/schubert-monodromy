module

public import Schubert.BKPCapacity
public import Schubert.BKPRoom

/-! # Two different degree paths and one positive transition -/

@[expose] public section

noncomputable section
namespace Schubert.KP
open Presentation
open scoped Classical

variable {k m s : ℕ}

namespace Opening
open Room Local

variable {x y t l b c : ℕ}

/-- A positively weighted opening and enough capacity in the residual shape.
There is also a second opening with the same property of fillability. -/
def Good (a : Fin s → ℕ) (_z : Move k m x y t l b c) : Prop :=
  ((0 < c ∧ b < x) ∨ (c = 0 ∧ y < b ∧ l < m)) ∧
  m-l ≤ load a (s+1-k) ∧ (c ≤ 1 ∨ m-l+(m-b) ≤ load a (s+2-k))

theorem second (z : Move k m x y t l b c) (a : Fin s → ℕ)
    (cap : ∀ i, a i < m) (area : x+y+t+(∑ i,a i) = k*m)
    (hs : k ≤ s+1) (h : Good a z) :
    ∃ (l' b' c' : ℕ) (z' : Move k m x y t l' b' c'),
      z'.toShape ≠ z.toShape ∧ Room z'.toShape a := by
  have hk := z.hk
  have mid := z.mid
  have end2 := z.end2
  have end3 := z.end3
  have sz := z.size
  have lc := z.lc
  have top := z.top
  have rank := z.rank
  obtain ⟨d,e,f⟩ := h
  by_cases u : c = 0
  · have hb : y < b := by omega
    let z' : Move k m x y t (l+1) (b-1) 0 :=
      ⟨hk,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
    refine ⟨_,_,_,z',?_,z'.room a cap area hs (by omega) (.inl (by omega))⟩
    intro eq
    have := congrFun (congrArg Subtype.val eq) ⟨0,by omega⟩
    simp [Move.toShape] at this
  by_cases v : l = m
  · let z' : Move k m x y t l (b+1) (c-1) :=
      ⟨hk,lc,top,by omega,by omega,by omega,by omega,by omega⟩
    refine ⟨_,_,_,z',?_,z'.room a cap area hs e (by omega)⟩
    intro eq
    have := congrFun (congrArg Subtype.val eq) ⟨1,hk⟩
    simp [Move.toShape] at this
  let z' : Move k m x y t (l+1) b (c-1) :=
    ⟨hk,by omega,by omega,mid,end2,by omega,by omega,by omega⟩
  refine ⟨_,_,_,z',?_,z'.room a cap area hs (by omega) (by omega)⟩
  intro eq
  have := congrFun (congrArg Subtype.val eq) ⟨0,by omega⟩
  simp [Move.toShape] at this

theorem Move.fill (z : Move k m x y t l b c) {a : Fin s → ℕ} (ha : Monotone a)
    (h : Room z.toShape a) : 0 < product a z.toShape (rect k m) := by
  rw [product_trail]
  have h' : Nonempty (Alternant.Trail z.toShape.val (rect k m).val a) := room_fill _ _ ha h
  simpa [Fintype.card_pos_iff] using h'

theorem two_paths (p : ℕ) (a : Fin s → ℕ) {x u v : Shape k m}
    (ne : v ≠ u) (hu : Step p x u) (hv : Step p x v)
    (fu : 0 < product a u (rect k m)) (fv : 0 < product a v (rect k m)) :
    1 < (H p * product a : Mat k m) x (rect k m) := by
  rw [Matrix.mul_apply]
  have sub : ({v,u} : Finset (Shape k m)) ⊆ Finset.univ := Finset.subset_univ _
  apply lt_of_lt_of_le _ (Finset.sum_le_sum_of_subset_of_nonneg sub (fun z _ _ =>
    mul_nonneg (ordinary_nonneg _ _ _) (weight_nonneg _ _ _)))
  rw [Finset.sum_pair ne]
  simp [H,hu,hv]
  omega

theorem success (z : Move k m x y t l b c) (a : Fin s → ℕ) (ha : Monotone a)
    (cap : ∀ i, a i < m) (area : x+y+t+(∑ i,a i) = k*m) (hs : k ≤ s+1)
    (xy : y ≤ x-1) (xm : x-1 < m) (xx : 0 < x) (h : Good a z) :
    0 < (loss t * product a : Mat k m) (pair z.hk xy xm) (rect k m) ∧
    1 < (H t * product a : Mat k m) (taller z.hk xy xm) (rect k m) := by
  obtain ⟨l',b',c',z',ne,hr⟩ := second z a cap area hs h
  have pos := z.fill ha (z.room a cap area hs h.2.1 h.2.2)
  refine ⟨?_,two_paths _ _ ne (z.step xy xm xx) (z'.step xy xm xx) pos (z'.fill ha hr)⟩
  rw [Matrix.mul_apply]
  exact Finset.sum_pos' (fun i _ => mul_nonneg (defect_nonneg _ _ _) (weight_nonneg _ _ _))
    ⟨z.toShape,Finset.mem_univ _,mul_pos (z.positive xy xm xx h.1) pos⟩

end Opening
end Schubert.KP
