module

public import ThreeGlobal.ExchangeImages
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Ordered pairs in a subset action

Two ordered pairs of j-subsets are conjugate exactly when the two
intersection sizes agree. The four membership patterns give the
permutation, and every intersection size from zero through j occurs
when there are at least 2j letters.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Equiv Finset Letters

variable {Λ Γ Ω G : Type} [Group G] {π : G →* Perm Ω} {j : ℕ}

section Patterns

variable [Fintype Λ] [DecidableEq Λ]

private def pattern (X Y : Subsets Λ j) (x : Λ) : Bool × Bool :=
  (decide (x ∈ X.val), decide (x ∈ Y.val))

private theorem pattern_card (X Y : Subsets Λ j) (p : Bool × Bool) :
    Fintype.card {x // pattern X Y x = p} =
      match p with
      | (true,true) => (X.val ∩ Y.val).card
      | (true,false) => j - (X.val ∩ Y.val).card
      | (false,true) => j - (X.val ∩ Y.val).card
      | (false,false) => Fintype.card Λ - (2*j - (X.val ∩ Y.val).card) := by
  rw [Fintype.card_subtype]
  rcases p with ⟨_|_,_|_⟩
  · have e : {x ∈ (univ : Finset Λ) | pattern X Y x = (false,false)} = (X.val ∪ Y.val)ᶜ := by
      ext x
      simp [pattern]
    rw [e,card_compl]
    have h := card_union_add_card_inter X.val Y.val
    rw [X.property,Y.property] at h
    simp only
    omega
  · have e : {x ∈ (univ : Finset Λ) | pattern X Y x = (false,true)} = Y.val \ X.val := by
      ext x
      simp [pattern,and_comm]
    rw [e,card_sdiff,Y.property]
  · have e : {x ∈ (univ : Finset Λ) | pattern X Y x = (true,false)} = X.val \ Y.val := by
      ext x
      simp [pattern]
    rw [e,card_sdiff,X.property,inter_comm]
  · congr 1
    ext x
    simp [pattern]

theorem subset_pair_iff (X Y U V : Subsets Λ j) :
    (∃ p, subsetAction Λ j p X = U ∧ subsetAction Λ j p Y = V) ↔
      (X.val ∩ Y.val).card = (U.val ∩ V.val).card := by
  constructor
  · rintro ⟨p,rfl,rfl⟩
    change _ = (X.val.map p.toEmbedding ∩ Y.val.map p.toEmbedding).card
    rw [← map_inter,card_map]
  intro h
  have hc (c : Bool × Bool) :
      Fintype.card {x // pattern X Y x = c} = Fintype.card {x // pattern U V x = c} := by
    rw [pattern_card,pattern_card,h]
  let d := fun c => Fintype.equivOfCardEq (hc c)
  let p : Perm Λ := ofFiberEquiv d
  have hp (x : Λ) : pattern U V x = pattern X Y (p.symm x) := by
    have he : pattern U V (p (p.symm x)) = pattern X Y (p.symm x) := ofFiberEquiv_map d _
    rwa [apply_symm_apply] at he
  refine ⟨p,Subtype.ext (Finset.ext fun x => ?_),Subtype.ext (Finset.ext fun x => ?_)⟩
  · exact (mem_subsetPerm p X x).trans (decide_eq_decide.mp (congrArg Prod.fst (hp x))).symm
  exact (mem_subsetPerm p Y x).trans (decide_eq_decide.mp (congrArg Prod.snd (hp x))).symm

theorem subset_intersection_occurs (hn : 2*j ≤ Fintype.card Λ) (t : Fin (j+1)) :
    ∃ X Y : Subsets Λ j, (X.val ∩ Y.val).card = t.val := by
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq
    (show j ≤ (univ : Finset Λ).card by rw [card_univ]; omega)
  obtain ⟨c,hc,dc⟩ := exists_subset_card_eq (show t.val ≤ s.card by omega)
  obtain ⟨d,hd,dd⟩ := exists_subset_card_eq (show j - t.val ≤ sᶜ.card by rw [card_compl]; omega)
  have hsd : Disjoint s d := Finset.disjoint_left.mpr fun _ hx hy => (mem_compl.mp (hd hy)) hx
  have hcd : Disjoint c d := hsd.mono_left hc
  have hi : s ∩ (c ∪ d) = c := by
    ext x
    rw [mem_inter,mem_union]
    exact ⟨fun h => h.2.resolve_right (Finset.disjoint_left.mp hsd h.1),
      fun h => ⟨hc h,.inl h⟩⟩
  refine ⟨⟨s,hs⟩,⟨c ∪ d,?_⟩,(congrArg Finset.card hi).trans dc⟩
  rw [card_union_of_disjoint hcd,dc,dd]
  omega

end Patterns

/-- Relabeling the finite alphabet preserves the full subset action. -/
theorem subset_relabel (e : Λ ≃ Γ) (j : ℕ) :
    ∃ d : Subsets Λ j ≃ Subsets Γ j,
      SameAction (subsetAction Λ j) (subsetAction Γ j) d := by
  let d : Subsets Λ j ≃ Subsets Γ j := e.finsetCongr.subtypeEquiv
    (fun s => by rw [finsetCongr_apply,card_map])
  have h (p : Perm Λ) (s : Subsets Λ j) :
      d (subsetAction Λ j p s) = subsetAction Γ j (e.permCongr p) (d s) := by
    apply Subtype.ext
    change (s.val.map p.toEmbedding).map e.toEmbedding =
      (s.val.map e.toEmbedding).map (e.permCongr p).toEmbedding
    rw [map_map,map_map]
    refine congrArg (fun f => s.val.map f) (Function.Embedding.ext fun x => ?_)
    change e (p x) = e.permCongr p (e x)
    rw [permCongr_apply,symm_apply_apply]
  refine ⟨d,⟨fun p => ⟨_,h p⟩,?_⟩⟩
  intro q
  obtain ⟨p,rfl⟩ := e.permCongr.surjective q
  exact ⟨p,h p⟩

/-- The intersection size is a complete invariant of ordered pairs
for any action having this permutation image. -/
theorem SameAction.subset_pair [Fintype Λ] [DecidableEq Λ] {e : Ω ≃ Subsets Λ j}
    (h : SameAction π (subsetAction Λ j) e) (x y z w : Ω) :
    (∃ g, π g x = z ∧ π g y = w) ↔
      ((e x).val ∩ (e y).val).card = ((e z).val ∩ (e w).val).card := by
  rw [← subset_pair_iff]
  constructor
  · rintro ⟨g,rfl,rfl⟩
    obtain ⟨p,hp⟩ := h.forward g
    exact ⟨p,(hp _).symm,(hp _).symm⟩
  rintro ⟨p,hx,hy⟩
  obtain ⟨g,hg⟩ := h.backward p
  exact ⟨g,e.injective ((hg _).trans hx),e.injective ((hg _).trans hy)⟩

theorem subset_degree [Fintype Λ] (e : Ω ≃ Subsets Λ j) :
    Nat.card Ω = (Fintype.card Λ).choose j := by
  rw [Nat.card_congr e,Nat.card_eq_fintype_card]
  exact Fintype.card_finset_len j

end ThreePlane.Exchange
