module

public import Mathlib.Data.Fintype.EquivFin

/-!
# Cliques of single exchanges

Fix one vertex of a clique of equal-sized finite sets. Each other vertex
drops one element and adds another. Two exchanges must agree on the
dropped element or on the added element. Consequently all vertices
contain a common set of size j − 1 or lie in a common set of size j + 1.
-/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Adjacent

private theorem axis {I X Y : Type} {a : I → X} {b : I → Y}
    (meet : ∀ i l, a i = a l ∨ b i = b l)
    (separate : ∀ i l, a i = a l → b i = b l → i = l) :
    ((∀ i l, a i = a l) ∧ Function.Injective b) ∨
      ((∀ i l, b i = b l) ∧ Function.Injective a) := by
  by_cases fixed : ∀ i l, a i = a l
  · exact .inl ⟨fixed, fun i l e => separate i l (fixed i l) e⟩
  have same (i l) : b i = b l := by
    by_contra ne
    have e := (meet i l).resolve_right ne
    have eq (k) : a k = a i := by
      rcases meet k i with u | u
      · exact u
      rcases meet k l with v | v
      · exact v.trans e.symm
      exact (ne (u.symm.trans v)).elim
    exact fixed fun k m => (eq k).trans (eq m).symm
  exact .inr ⟨same, fun i l e => separate i l e (same i l)⟩

variable {Λ : Type} [DecidableEq Λ] {j t : ℕ}

private theorem difference {S T : Finset Λ} (h : (S \ T).card = 1) :
    ∃ x, ∀ y : Λ, y ∈ S ∧ y ∉ T ↔ y = x := by
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp h
  exact ⟨x, fun y => by rw [← Finset.mem_sdiff,hx,Finset.mem_singleton]⟩

variable [Fintype Λ]

/-- The other vertices inject into the fixed vertex or its complement. -/
private theorem neighbors (S : Finset Λ) (T : Fin t → Finset Λ)
    (drop : ∀ i, (S \ T i).card = 1) (add : ∀ i, (T i \ S).card = 1)
    (edge : ∀ i l, i ≠ l → (T i \ T l).card = 1) :
    t ≤ S.card ∨ t ≤ Fintype.card Λ - S.card := by
  obtain ⟨a,ha⟩ := Classical.axiomOfChoice fun i => difference (drop i)
  obtain ⟨b,hb⟩ := Classical.axiomOfChoice fun i => difference (add i)
  have out (i) : a i ∈ S ∧ a i ∉ T i := (ha i _).mpr rfl
  have into (i) : b i ∈ T i ∧ b i ∉ S := (hb i _).mpr rfl
  have meet (i l) : a i = a l ∨ b i = b l := by
    by_cases ne : a i = a l
    · exact .inl ne
    right
    by_contra nb
    obtain ⟨x,hx⟩ := difference (edge i l (fun e => ne (congrArg a e)))
    have keep : a l ∈ T i := by
      by_contra h
      exact ne ((ha i _).mp ⟨(out l).1,h⟩).symm
    have u := (hx _).mp ⟨keep,(out l).2⟩
    have v := (hx _).mp ⟨(into i).1,fun h => nb ((hb l _).mp ⟨h,(into i).2⟩)⟩
    exact (into i).2 ((u.trans v.symm) ▸ (out l).1)
  have separate (i l) (u : a i = a l) (v : b i = b l) : i = l := by
    by_contra ne
    obtain ⟨x,hx⟩ := difference (edge i l ne)
    obtain ⟨hx₁,hx₂⟩ := (hx x).mpr rfl
    by_cases h : x ∈ S
    · exact ((ha i _).mpr (((ha l _).mp ⟨h,hx₂⟩).trans u.symm)).2 hx₁
    exact hx₂ ((hb l _).mpr (((hb i _).mp ⟨hx₁,h⟩).trans v)).1
  rcases axis meet separate with ⟨_,inj⟩ | ⟨_,inj⟩
  · right
    let f : Fin t → ↥(Sᶜ) := fun i => ⟨b i,Finset.mem_compl.mpr (into i).2⟩
    have h := Fintype.card_le_of_injective f (fun _ _ e => inj (congrArg Subtype.val e))
    rwa [Fintype.card_fin,Fintype.card_coe,Finset.card_compl] at h
  left
  let f : Fin t → ↥S := fun i => ⟨a i,(out i).1⟩
  have h := Fintype.card_le_of_injective f (fun _ _ e => inj (congrArg Subtype.val e))
  rwa [Fintype.card_fin,Fintype.card_coe] at h

private theorem bound (hi : 2*j ≤ Fintype.card Λ)
    (f : Fin t → {s : Finset Λ // s.card = j})
    (edge : ∀ i l, i ≠ l → ((f i).val \ (f l).val).card = 1) :
    t ≤ Fintype.card Λ - j + 1 := by
  cases t with
  | zero => exact Nat.zero_le _
  | succ t =>
    have h := neighbors (f 0).val (fun i : Fin t => (f i.succ).val)
      (fun i => edge 0 _ (Fin.succ_ne_zero i).symm)
      (fun i => edge _ 0 (Fin.succ_ne_zero i))
      (fun i l ne => edge _ _ (fun e => ne (Fin.succ_injective _ e)))
    rw [(f 0).property] at h
    omega

/-- Extend a fixed (j − 1)-subset by distinct elements of its complement. -/
private theorem star (lo : 1 ≤ j) (hi : j ≤ Fintype.card Λ)
    (h : t ≤ Fintype.card Λ - j + 1) :
    ∃ f : Fin t → {s : Finset Λ // s.card = j},
      ∀ i l, i ≠ l → ((f i).val \ (f l).val).card = 1 := by
  obtain ⟨S,_,hs⟩ := Finset.exists_subset_card_eq
    (show j-1 ≤ (Finset.univ : Finset Λ).card by rw [Finset.card_univ]; omega)
  have n : Fintype.card (Fin t) ≤ Fintype.card ↥(Sᶜ) := by
    rw [Fintype.card_fin,Fintype.card_coe,Finset.card_compl,hs]
    omega
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le n
  let x (i : Fin t) := (u i).val
  have hx (i) : x i ∉ S := Finset.mem_compl.mp (u i).property
  have size (i) : (insert (x i) S).card = j := by
    rw [Finset.card_insert_of_notMem (hx i),hs]
    omega
  refine ⟨fun i => ⟨_,size i⟩,fun i l ne => Finset.card_eq_one.mpr ⟨x i,?_⟩⟩
  change insert (x i) S \ insert (x l) S = {x i}
  have diff : x i ≠ x l := fun e => ne (u.injective (Subtype.ext e))
  apply Finset.ext
  intro y
  rw [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · exact fun e => e.1.resolve_right fun z => e.2 (.inr z)
  rintro rfl
  exact ⟨.inl rfl,fun e => e.elim diff (hx i)⟩

theorem sharp (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ) :
    (∃ f : Fin t → {s : Finset Λ // s.card = j},
      ∀ i l, i ≠ l → ((f i).val \ (f l).val).card = 1) ↔
      t ≤ Fintype.card Λ - j + 1 :=
  ⟨fun ⟨f,h⟩ => bound hi f h,star lo (by omega)⟩

end ThreePlane.Exchange.Wreath.Adjacent
