module

public import Mathlib.Data.Fintype.Card

/-!
# A triangle crossing a Johnson distance threshold

Exchange one of the r letters that differ between two j-subsets.
The intermediate subset is closer than r to both endpoints.
-/

@[expose] public section
namespace ThreePlane.Exchange.Wreath

open Finset

theorem johnson_triangle {Λ : Type} [Fintype Λ] [DecidableEq Λ] {j r : ℕ}
    (hi : 2*j ≤ Fintype.card Λ) (hr : 2 ≤ r) (top : r ≤ j) :
    ∃ x y z : {s : Finset Λ // s.card = j},
      (x.val \ y.val).card < r ∧ (y.val \ z.val).card < r ∧ (x.val \ z.val).card = r := by
  obtain ⟨x,_,hx⟩ := exists_subset_card_eq (show j ≤ (univ : Finset Λ).card by
    rw [card_univ]
    omega)
  obtain ⟨p,hpx,hp⟩ := exists_subset_card_eq (show r ≤ x.card by omega)
  obtain ⟨q,hqx,hq⟩ := exists_subset_card_eq (show r ≤ (univ \ x).card by
    rw [card_univ_sdiff]
    omega)
  have outside {i : Λ} (h : i ∈ q) : i ∉ x := (mem_sdiff.mp (hqx h)).2
  let z := (x \ p) ∪ q
  have hz : z.card = j := by
    have d : Disjoint (x \ p) q := disjoint_left.mpr fun _ h k =>
      outside k (mem_sdiff.mp h).1
    unfold z
    rw [card_union_of_disjoint d, card_sdiff_of_subset hpx, hx, hp, hq]
    omega
  have diff : x \ z = p := by
    ext i
    constructor
    · intro h
      obtain ⟨ix,iz⟩ := mem_sdiff.mp h
      by_contra ip
      exact iz (mem_union.mpr (.inl (mem_sdiff.mpr ⟨ix,ip⟩)))
    intro ip
    refine mem_sdiff.mpr ⟨hpx ip,fun iz => ?_⟩
    rcases mem_union.mp iz with h|h
    · exact (mem_sdiff.mp h).2 ip
    exact outside h (hpx ip)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < p.card by omega)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < q.card by omega)
  let y := insert b (x.erase a)
  have hy : y.card = j := by
    have out : b ∉ x.erase a := fun h => outside hb (mem_erase.mp h).2
    unfold y
    rw [card_insert_of_notMem out, card_erase_of_mem (hpx ha), hx]
    omega
  have xy : x \ y ⊆ {a} := by
    intro i h
    obtain ⟨ix,iy⟩ := mem_sdiff.mp h
    apply mem_singleton.mpr
    by_contra ne
    exact iy (mem_insert_of_mem (mem_erase.mpr ⟨ne,ix⟩))
  have yz : y \ z ⊆ p.erase a := by
    intro i h
    obtain ⟨iy,iz⟩ := mem_sdiff.mp h
    rcases mem_insert.mp iy with rfl|h
    · exact (iz (mem_union.mpr (.inr hb))).elim
    obtain ⟨ne,ix⟩ := mem_erase.mp h
    exact mem_erase.mpr ⟨ne,diff ▸ mem_sdiff.mpr ⟨ix,iz⟩⟩
  refine ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,lt_of_le_of_lt (card_le_card xy) ?_,
    lt_of_le_of_lt (card_le_card yz) ?_,?_⟩
  · rw [card_singleton]
    omega
  · rw [card_erase_of_mem ha,hp]
    omega
  change (x \ z).card = r
  rw [diff,hp]

end ThreePlane.Exchange.Wreath
