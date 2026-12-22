module

public import Schubert.CyclicMarks

@[expose] public section

/-! # The clique obstruction for k-element sets

If every two rows differ by at most one exchange, then the rows have
a common core of size at least k − 1, or fit in k + 1 elements. The
argument allows repeated rows.
-/

namespace Schubert.Cyclic
open Finset
variable {β ι : Type*} [DecidableEq ι] {k : ℕ}

/-- For two rows extending a reference row by different new elements,
any element removed in the first must also be absent in the second. -/
private theorem same_loss (S T U : Finset ι)
    (st : (T \ S).card ≤ 1) (tu : (U \ T).card ≤ 1)
    {x y i : ι} (hx : x ∈ T \ S) (hy : y ∈ U \ S) (hne : x ≠ y) (hi : i ∈ S \ T) :
    i ∈ S \ U := by
  have hy' : y ∈ U \ T := mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,fun h =>
    hne (card_le_one_iff.mp st hx (mem_sdiff.mpr ⟨h,(mem_sdiff.mp hy).2⟩))⟩
  refine mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,fun h => ?_⟩
  have he : y = i := card_le_one_iff.mp tu hy' (mem_sdiff.mpr ⟨h,(mem_sdiff.mp hi).2⟩)
  exact (mem_sdiff.mp hy).2 (he.symm ▸ (mem_sdiff.mp hi).1)

/-- The Johnson graph clique dichotomy, for a family whose union is
the entire finite ground set. -/
theorem clique_dichotomy [Fintype ι] (I : β → Finset ι) (size : ∀ b, (I b).card = k)
    (cover : ∀ i, ∃ b, i ∈ I b) (near : ∀ b c, (I b \ I c).card ≤ 1) :
    Fintype.card ι ≤ k + 1 ∨
      ∃ C : Finset ι, C.card + 1 = k ∧ ∀ b, C ⊆ I b := by
  by_cases h : Fintype.card ι ≤ k + 1
  · exact Or.inl h
  right
  obtain ⟨t⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  obtain ⟨a,_⟩ := cover t
  have outs : 1 < (univ \ I a).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,size]
    omega
  obtain ⟨x,y,hx,hy,ne⟩ := one_lt_card_iff.mp outs
  obtain ⟨b,hb⟩ := cover x
  obtain ⟨c,hc⟩ := cover y
  have xb : x ∈ I b \ I a := mem_sdiff.mpr ⟨hb,(mem_sdiff.mp hx).2⟩
  have yc : y ∈ I c \ I a := mem_sdiff.mpr ⟨hc,(mem_sdiff.mp hy).2⟩
  have diff (p q : β) : (I p \ I q).card = (I q \ I p).card :=
    card_sdiff_comm ((size p).trans (size q).symm)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (I a \ I b).card by
    rw [diff]; exact card_pos.mpr ⟨x,xb⟩)
  have hi' := same_loss _ _ _ (near b a) (near c b) xb yc ne hi
  refine ⟨(I a).erase i,?_,?_⟩
  · exact (card_erase_add_one (mem_sdiff.mp hi).1).trans (size a)
  · intro d j hj
    obtain ⟨hne,mem⟩ := mem_erase.mp hj
    by_contra miss
    have jd : j ∈ I a \ I d := mem_sdiff.mpr ⟨mem,miss⟩
    obtain ⟨z,zd⟩ := card_pos.mp (show 0 < (I d \ I a).card by
      rw [diff]; exact card_pos.mpr ⟨j,jd⟩)
    apply hne
    apply card_le_one_iff.mp (near a d) jd
    by_cases xz : x = z
    · exact same_loss _ _ _ (near c a) (near d c) yc zd (xz ▸ ne.symm) hi'
    · exact same_loss _ _ _ (near b a) (near d b) xb zd xz hi

end Schubert.Cyclic
