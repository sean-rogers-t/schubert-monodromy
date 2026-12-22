module

public import Schubert.ColorClique

@[expose] public section

/-! # Two positions in a balanced coloring

Under the two numerical inequalities the existing coloring already has
a pair of rows with two private entries each. No recoloring is used.
-/

noncomputable section
namespace Schubert.Cyclic
open Finset

variable {β ι : Type*} [Fintype ι] {a : ι → ℕ} {k : ℕ}

/-- Marks using the given color. -/
def row (color : ∀ i, Fin (a i) ↪ β) (b : β) : Finset ι := by
  classical
  exact univ.filter fun i => b ∈ Set.range (color i)

@[simp] theorem mem_row {color : ∀ i, Fin (a i) ↪ β} {b : β} {i : ι} :
    i ∈ row color b ↔ b ∈ Set.range (color i) := by
  classical
  simp [row]

variable (color : ∀ i, Fin (a i) ↪ β)
    (bal : ∀ b : β, Nonempty (Fin k ≃ {i : ι // b ∈ Set.range (color i)}))

include bal in
theorem row_card (b : β) : (row color b).card = k := by
  classical
  obtain ⟨e⟩ := bal b
  have h := Fintype.card_congr e
  rw [Fintype.card_fin,Fintype.card_subtype] at h
  exact h.symm

variable [Fintype β]

theorem all_rows_iff (i : ι) : (∀ b, i ∈ row color b) ↔ a i = Fintype.card β := by
  simp only [mem_row]
  change Function.Surjective (color i) ↔ _
  have h := Fintype.bijective_iff_injective_and_card (color i)
  rw [Fintype.card_fin] at h
  exact ⟨fun hs => (h.mp ⟨(color i).injective,hs⟩).2,
    fun he => (h.mpr ⟨(color i).injective,he⟩).surjective⟩

variable [DecidableEq ι] (pos : ∀ i, 0 < a i) (many : k + 2 ≤ Fintype.card ι)
    (few : (univ.filter fun i => a i = Fintype.card β).card + 2 ≤ k)

include bal pos many few in
theorem double_color :
    ∃ A B : β, A ≠ B ∧ 2 ≤ (row color A \ row color B).card ∧
      2 ≤ (row color B \ row color A).card := by
  have size := row_card color bal
  have cover (i : ι) : ∃ b, i ∈ row color b :=
    ⟨_,mem_row.mpr ⟨⟨0,pos i⟩,rfl⟩⟩
  by_contra h
  have near (A B : β) : (row color A \ row color B).card ≤ 1 := by
    by_contra hn
    have ge : 2 ≤ (row color A \ row color B).card := by omega
    have ne : A ≠ B := by rintro rfl; simp at ge
    apply h
    refine ⟨A,B,ne,ge,?_⟩
    rwa [card_sdiff_comm ((size B).trans (size A).symm)]
  rcases clique_dichotomy _ size cover near with alt | ⟨C,hC,sub⟩
  · omega
  have le : C ⊆ univ.filter fun i => a i = Fintype.card β :=
    fun i hi => mem_filter.mpr ⟨mem_univ _,(all_rows_iff color i).mp (fun b => sub b hi)⟩
  have := card_le_card le
  omega

/-- The two selected slots are exclusive. The remaining rows, each
of size k − 1, are distinct and avoid both selected marks. -/
structure Exchange (k : ℕ) (A B : β) (i j : ι) : Prop where
  colors : A ≠ B
  marks : i ≠ j
  left : i ∈ row color A
  right : j ∈ row color B
  cross_left : i ∉ row color B
  cross_right : j ∉ row color A
  left_size : ((row color A).erase i).card = k - 1
  right_size : ((row color B).erase j).card = k - 1
  distinct : (row color A).erase i ≠ (row color B).erase j
  avoid : ∀ t ∈ (row color A).erase i ∪ (row color B).erase j, t ≠ i ∧ t ≠ j

include bal pos many few in
theorem exchange : ∃ (A B : β) (i j : ι), Exchange color k A B i j := by
  obtain ⟨A,B,ne,h₁,h₂⟩ := double_color color bal pos many few
  obtain ⟨i,t,hi,ht,it⟩ := one_lt_card_iff.mp h₁
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (row color B \ row color A).card by omega)
  obtain ⟨ia,ib⟩ := mem_sdiff.mp hi
  obtain ⟨jb,ja⟩ := mem_sdiff.mp hj
  refine ⟨A,B,i,j,ne,fun e => ja (e ▸ ia),ia,jb,ib,ja,?_,?_,?_,?_⟩
  · rw [card_erase_of_mem ia,row_card color bal]
  · rw [card_erase_of_mem jb,row_card color bal]
  · intro eq
    have h : t ∈ (row color A).erase i := mem_erase.mpr ⟨it.symm,(mem_sdiff.mp ht).1⟩
    rw [eq] at h
    exact (mem_sdiff.mp ht).2 (mem_erase.mp h).2
  · intro x hx
    rcases mem_union.mp hx with left | right
    · exact ⟨(mem_erase.mp left).1,fun e => ja (e ▸ (mem_erase.mp left).2)⟩
    · exact ⟨fun e => ib (e ▸ (mem_erase.mp right).2),(mem_erase.mp right).1⟩

end Schubert.Cyclic
