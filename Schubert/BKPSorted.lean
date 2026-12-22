module

public import Schubert.BKPRoomLoad
public import Schubert.BKPPairShape
public import Schubert.BKPPositive

/-! # A positive opening move with a prescribed two-row start -/

@[expose] public section

noncomputable section
namespace Schubert.KP
open Presentation
open scoped Classical

variable {k m s : ℕ}

namespace Opening
open Room Local

variable {x y t l b c : ℕ}

/-- An admissible target with at most three nonzero rows after the
first strip of size t from (x,y). -/
structure Move (k m x y t l b c : ℕ) : Prop where
  hk : 2 ≤ k
  lc : l ≤ m
  top : x ≤ l
  mid : y ≤ b
  end2 : b ≤ x
  end3 : c ≤ y
  rank : k = 2 → c = 0
  size : l+b+c = x+y+t

def Move.toShape (z : Move k m x y t l b c) : Shape k m :=
  ⟨fun i => if i.val = 0 then l else if i.val = 1 then b else if i.val = 2 then c else 0, by
    intro i j hj
    have := z.top
    have := z.end2
    have := z.end3
    have := z.mid
    dsimp only
    split_ifs <;> omega, by
    intro i
    have := z.top
    have := z.lc
    have := z.end2
    have := z.end3
    have := z.mid
    dsimp only
    split_ifs <;> omega⟩

theorem short_sum (hk : 2 ≤ k) (f : Fin k → ℕ)
    (h : ∀ i, f i = if i.val = 0 then l else if i.val = 1 then b else if i.val = 2 then c else 0)
    (hc : k = 2 → c = 0) : ∑ i, f i = l+b+c := by
  have aux (r p : ℕ) (hr : r < k) :
      (∑ i : Fin k, if i.val = r then p else 0) = p := by
    simp_rw [show ∀ i : Fin k, (i.val = r) = (i = ⟨r,hr⟩) from fun i => propext ⟨fun e => Fin.ext e,fun e => congrArg Fin.val e⟩]
    simp
  have last : (∑ i : Fin k, if i.val = 2 then c else 0) = c := by
    by_cases h2 : 2 < k
    · exact aux _ _ h2
    simp [hc (by omega)]
  have e (i : Fin k) : f i =
      (if i.val = 0 then l else 0) + (if i.val = 1 then b else 0) + (if i.val = 2 then c else 0) := by
    rw [h i]
    split_ifs <;> omega
  simp_rw [e]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,aux 0 _ (by omega),aux 1 _ hk,last]

theorem Move.sum (z : Move k m x y t l b c) : ∑ i, z.toShape.val i = l+b+c :=
  short_sum z.hk _ (fun _ => rfl) z.rank

theorem Move.step (z : Move k m x y t l b c)
    (xy : y ≤ x-1) (xm : x-1 < m) (xx : 0 < x) :
    Step t (taller z.hk xy xm) z.toShape := by
  have up := z.top
  have mid := z.mid
  have low := z.end3
  have h := z.end2
  refine ⟨?_,?_,?_⟩
  · intro i
    simp only [taller,twoRows,toShape]
    split_ifs <;> omega
  · intro i j hij
    simp only [taller,twoRows,toShape]
    split_ifs <;> omega
  have old : ∑ i, (taller z.hk xy xm).val i = (x-1+1)+y+0 := by
    apply short_sum z.hk _ _ (fun _ => rfl)
    intro i
    simp [taller,twoRows]
  rw [z.sum,old,z.size]
  omega

theorem Move.positive (z : Move k m x y t l b c)
    (xy : y ≤ x-1) (xm : x-1 < m) (xx : 0 < x)
    (strong : (0 < c ∧ b < x) ∨ (c = 0 ∧ y < b ∧ l < m)) :
    0 < loss t (pair z.hk xy xm) z.toShape := by
  have h := z.hk
  have low := z.end3
  have top := z.end2
  rcases strong with ⟨hc,hb⟩|⟨hc,hb,hl⟩
  · have k3 : 2 < k := by have := z.rank; omega
    refine loss_pos (i:=⟨2,k3⟩) (a:=⟨1,h⟩) rfl (pair_box z.hk xy xm)
      (z.step xy xm xx) (mem_last.mpr ⟨?_,?_⟩) (by exact Nat.lt_succ_self 1) ?_
    · simpa [toShape,pair,twoRows]
    · intro i j ij
      simp only [pair,twoRows,toShape,delta,Fin.ext_iff]
      split_ifs <;> omega
    simp [toShape]
    omega
  refine loss_pos (i:=⟨1,h⟩) (a:=⟨0,by omega⟩) rfl (pair_box z.hk xy xm)
    (z.step xy xm xx) (mem_last.mpr ⟨?_,?_⟩) (by exact Nat.zero_lt_one) ?_
  · simpa [toShape,pair,twoRows]
  · intro i j ij
    simp only [pair,twoRows,toShape,delta,Fin.ext_iff]
    split_ifs <;> omega
  simpa [toShape]

end Opening
end Schubert.KP
