module

public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Basic

/-!
# Two prescribed subsets and additional disjoint subsets

The first two j-subsets differ by r elements and use j+r letters.
Each additional subset must use j new letters.
-/

@[expose] public section
namespace ThreePlane.Exchange.Wreath

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {j r t : ℕ}

/-- Reserve the letters of S and choose t disjoint j-subsets outside S. -/
private theorem pack_outside (S : Finset Λ) :
    (∃ f : Fin t → {s : Finset Λ // s.card = j},
      (∀ i, Disjoint S (f i).val) ∧
      ∀ i l, i ≠ l → Disjoint (f i).val (f l).val) ↔
    S.card + t*j ≤ Fintype.card Λ := by
  induction t generalizing S with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero]
    exact iff_of_true ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩ S.card_le_univ
  | succ t ih =>
    rw [Nat.succ_mul]
    constructor
    · rintro ⟨f,hS,hf⟩
      have h := (ih (S ∪ (f 0).val)).mp ⟨fun i => f i.succ,
        fun i => Finset.disjoint_union_left.mpr ⟨hS _,hf _ _ (Fin.succ_ne_zero i).symm⟩,
        fun i l ne => hf _ _ (fun e => ne (Fin.succ_injective _ e))⟩
      rw [Finset.card_union_of_disjoint (hS 0),(f 0).property] at h
      omega
    intro room
    obtain ⟨T,hT,size⟩ := Finset.exists_subset_card_eq
      (show j ≤ Sᶜ.card by rw [Finset.card_compl]; omega)
    have free : Disjoint S T := Finset.subset_compl_iff_disjoint_left.mp hT
    have bound : (S ∪ T).card + t*j ≤ Fintype.card Λ := by
      rw [Finset.card_union_of_disjoint free,size]
      omega
    obtain ⟨f,hS,hf⟩ := (ih (S ∪ T)).mpr bound
    let g : Fin (t+1) → {s : Finset Λ // s.card = j} := Fin.cases ⟨T,size⟩ f
    refine ⟨g,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact free
      | succ i => exact (Finset.disjoint_union_left.mp (hS i)).1
    intro i l
    cases i using Fin.cases <;> cases l using Fin.cases
    · exact fun ne => (ne rfl).elim
    · exact fun _ => (Finset.disjoint_union_left.mp (hS _)).2
    · exact fun _ => (Finset.disjoint_union_left.mp (hS _)).2.symm
    exact fun ne => hf _ _ (fun e => ne (congrArg Fin.succ e))

omit [Fintype Λ] in
private theorem full_distance (x y : {s : Finset Λ // s.card = j}) :
    (x.val \ y.val).card = j ↔ Disjoint x.val y.val := by
  rw [← Finset.sdiff_eq_self_iff_disjoint]
  exact ⟨fun h => Finset.eq_of_subset_of_card_le Finset.sdiff_subset
    (x.property.trans h.symm).le,fun h => (congrArg Finset.card h).trans x.property⟩

/-- For fixed first and second vertices only the size of their union matters. -/
private theorem extend_pair (x y : {s : Finset Λ // s.card = j})
    (h : (x.val \ y.val).card = r) :
    (∃ f : Fin t → {s : Finset Λ // s.card = j},
      (∀ i, (x.val \ (f i).val).card = j) ∧
      (∀ i, (y.val \ (f i).val).card = j) ∧
      ∀ i l, i ≠ l → ((f i).val \ (f l).val).card = j) ↔
    (t+1)*j+r ≤ Fintype.card Λ := by
  have size := Finset.card_sdiff_add_card x.val y.val
  rw [h,y.property] at size
  have total : (t+1)*j+r = (x.val ∪ y.val).card + t*j := by rw [Nat.succ_mul]; omega
  rw [total,← pack_outside]
  simp only [full_distance,Finset.disjoint_union_left,forall_and]
  exact exists_congr fun _ => and_assoc.symm

private theorem make_pair (hr : 1 ≤ r) (hj : r ≤ j) (room : j+r ≤ Fintype.card Λ) :
    ∃ x y : {s : Finset Λ // s.card = j}, (x.val \ y.val).card = r := by
  have large : j < (Finset.univ : Finset Λ).card := by rw [Finset.card_univ]; omega
  obtain ⟨S,_,size⟩ := Finset.exists_subset_card_eq large.le
  obtain ⟨A,hA,a⟩ := Finset.exists_subset_card_eq (show j-r ≤ S.card by omega)
  obtain ⟨B,hB,b⟩ := Finset.exists_subset_card_eq
    (show r ≤ Sᶜ.card by rw [Finset.card_compl]; omega)
  have out : Disjoint S B := Finset.subset_compl_iff_disjoint_left.mp hB
  have both : (A ∪ B).card = j := by
    rw [Finset.card_union_of_disjoint (out.mono_left hA),a,b,Nat.sub_add_cancel hj]
  refine ⟨⟨_,both⟩,⟨_,size⟩,?_⟩
  change ((A ∪ B) \ S).card = r
  rw [Finset.union_sdiff_distrib,Finset.sdiff_eq_empty_iff_subset.mpr hA,
    Finset.empty_union,Finset.sdiff_eq_self_of_disjoint out.symm,b]

/-- In a Johnson layer, ask for t additional vertices at maximum distance
from both endpoints of an r-step pair and from each other. -/
theorem almost_disjoint (hr : 1 ≤ r) (hj : r ≤ j) :
    (∃ x y : {s : Finset Λ // s.card = j}, ∃ f : Fin t → {s : Finset Λ // s.card = j},
      (x.val \ y.val).card = r ∧
      (∀ i, (x.val \ (f i).val).card = j) ∧
      (∀ i, (y.val \ (f i).val).card = j) ∧
      ∀ i l, i ≠ l → ((f i).val \ (f l).val).card = j) ↔
    (t+1)*j+r ≤ Fintype.card Λ := by
  constructor
  · rintro ⟨x,y,f,h,hx,hy,hf⟩
    exact (extend_pair x y h).mp ⟨f,hx,hy,hf⟩
  intro room
  have bound : j+r ≤ Fintype.card Λ := by rw [Nat.succ_mul] at room; omega
  obtain ⟨x,y,h⟩ := make_pair hr hj bound
  obtain ⟨f,hx,hy,hf⟩ := (extend_pair x y h).mpr room
  exact ⟨x,y,f,h,hx,hy,hf⟩

end ThreePlane.Exchange.Wreath
