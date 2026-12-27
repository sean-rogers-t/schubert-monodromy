module

public import ThreeGlobal.ExchangeOrderMoveSwap

/-!
# A pair of children with prescribed exchange size in one slice

Removing u letters from the fixed part and taking u letters outside
both children gives the desired pair. Applying the local transposition
to the second child increases the exchange size by exactly one.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Wreath

open Equiv Letters Finset

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {a b : Λ} {j u : ℕ}

theorem exchange_pair (ab : a ≠ b) (hi : 2*j ≤ Fintype.card Λ) (lt : u < j) :
    ∃ x y : Subsets Λ j, a ∈ x.val ∧ b ∉ x.val ∧ a ∈ y.val ∧ b ∉ y.val ∧
    (x.val \ y.val).card = u ∧
    (x.val \ (subsetAction Λ j (swap a b) y).val).card = u+1 := by
  have enough : j-1 ≤ ({a,b} : Finset Λ)ᶜ.card := by
    rw [card_compl,card_pair ab]
    omega
  obtain ⟨s,ss,sc⟩ := exists_subset_card_eq enough
  have as' : a ∉ s := fun h => mem_compl.mp (ss h) (by simp)
  have bs : b ∉ s := fun h => mem_compl.mp (ss h) (by simp)
  let x : Subsets Λ j := ⟨insert a s,by rw [card_insert_of_notMem as',sc]; omega⟩
  have ax : a ∈ x.val := mem_insert_self _ _
  have bx : b ∉ x.val := by simp [x,bs,ab.symm]
  obtain ⟨v,vs,vc⟩ := exists_subset_card_eq (show u ≤ s.card by omega)
  have vx : v ⊆ x.val := vs.trans (subset_insert _ _)
  obtain ⟨w,ws,wc⟩ := exists_subset_card_eq (show u ≤ (insert b x.val)ᶜ.card by
    rw [card_compl,card_insert_of_notMem bx,x.prop]
    omega)
  have bw : b ∉ w := fun h => mem_compl.mp (ws h) (mem_insert_self _ _)
  have out {c : Λ} (cx : c ∈ x.val) : c ∉ w :=
    fun h => mem_compl.mp (ws h) (mem_insert_of_mem cx)
  have size : (x.val \ v ∪ w).card = j := by
    rw [card_union_of_disjoint (disjoint_left.mpr fun _ h => out (mem_sdiff.mp h).1),
      card_sdiff_of_subset vx,x.prop,vc,wc]
    omega
  let y : Subsets Λ j := ⟨_,size⟩
  have ay : a ∈ y.val :=
    mem_union_left _ (mem_sdiff.mpr ⟨ax,fun av => as' (vs av)⟩)
  have by' : b ∉ y.val := fun h =>
    bx (mem_sdiff.mp ((mem_union.mp h).resolve_right bw)).1
  have diff : x.val \ y.val = v := by
    ext c
    rw [mem_sdiff]
    constructor
    · rintro ⟨cx,cy⟩
      exact Classical.byContradiction fun cv => cy (mem_union_left _ (mem_sdiff.mpr ⟨cx,cv⟩))
    intro cv
    exact ⟨vx cv,fun cy => (mem_sdiff.mp ((mem_union.mp cy).resolve_right (out (vx cv)))).2 cv⟩
  refine ⟨x,y,ax,bx,ay,by',by rw [diff,vc],?_⟩
  rw [(swap_move y ay by').eq,sdiff_insert_of_notMem bx,sdiff_erase ax,
    card_insert_of_notMem (fun h => (mem_sdiff.mp h).2 ay),diff,vc]

end ThreePlane.Exchange.Wreath
