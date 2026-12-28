module

public import ThreeGlobal.ExchangeNumberBase
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Preserving the distances on a bounded number of solutions

At one level a tuple of length t mentions at most t j letters. A single
injection on the union of those letters transports all its coordinates,
including repeated ones. Recurse on the tuple of parents.
-/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

open Equiv Letters Finset
open scoped Classical

/-- Alphabet sizes visible to tests on at most L solutions. -/
def truncate (L : ℕ) (xs : List (ℕ × ℕ)) :=
  xs.map fun p => (min p.1 (L*p.2),p.2)

theorem lift_subsets {Λ Γ : Type} [Fintype Λ] [Fintype Γ] {j L t : ℕ}
    (h : min (Fintype.card Λ) (L*j) ≤ Fintype.card Γ)
    (le : t ≤ L) (f : Fin t → Subsets Λ j) :
    ∃ g : Fin t → Subsets Γ j, ∀ i k,
      ((f i).val \ (f k).val).card = ((g i).val \ (g k).val).card := by
  let S := univ.biUnion fun i => (f i).val
  have size : Fintype.card ↥S ≤ Fintype.card Γ := by
    rw [Fintype.card_coe]
    apply le_trans _ h
    refine le_min (card_le_univ _) ?_
    calc
      S.card ≤ ∑ i : Fin t, (f i).val.card := card_biUnion_le
      _ = t*j := by simp [show ∀ i, (f i).val.card = j from fun i => (f i).property]
      _ ≤ L*j := Nat.mul_le_mul_right _ le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  let u (i) : Finset S := (f i).val.subtype (· ∈ S)
  have back (i) : (u i).map (Function.Embedding.subtype (· ∈ S)) = (f i).val :=
    subtype_map_of_mem fun _ hx => mem_biUnion.mpr ⟨i,mem_univ _,hx⟩
  have size' (i) : ((u i).map e).card = j := by
    rw [card_map, ← card_map (f := Function.Embedding.subtype (· ∈ S)), back, (f i).property]
  refine ⟨fun i => ⟨_,size' i⟩,fun i k => ?_⟩
  change _ = ((u i).map e \ (u k).map e).card
  rw [← back i, ← back k, ← Finset.map_sdiff, ← Finset.map_sdiff, card_map, card_map]

variable {G H Ω Ψ : Type} [Group G] [Group H] {π : G →* Perm Ω} {π' : H →* Perm Ψ}
    {z : Ω → Ω → ℕ} {w : Ψ → Ψ → ℕ} {xs ys : List (ℕ × ℕ)}

theorem lift_tuple (a : Numbering π xs z) (a' : Numbering π' ys w) {t L : ℕ}
    (h : truncate L xs = truncate L ys) (le : t ≤ L) (f : Fin t → Ω) :
    ∃ g : Fin t → Ψ, ∀ i j, z (f i) (f j) = w (g i) (g j) := by
  induction a generalizing H Ψ ys with
  | point one =>
    cases a' with
    | point single => exact ⟨fun _ => single.choose, fun _ _ => rfl⟩
    | layer => simp [truncate] at h
  | @layer _ _ _ _ Λ _ _ _ _ _ _ j e xs u prev _ _ _ ih =>
    cases a' with
    | point => simp [truncate] at h
    | @layer _ _ _ _ Γ _ _ _ _ _ _ k e' ys v prev' _ _ _ =>
      simp only [truncate,List.map_cons,List.cons.injEq,Prod.mk.injEq] at h
      obtain ⟨⟨size,rfl⟩,tail⟩ := h
      obtain ⟨p,hp⟩ := ih prev' tail (fun i => (e (f i)).1)
      obtain ⟨s,hs⟩ := lift_subsets (Γ := Γ) (size.trans_le (min_le_left ..)) le
        (fun i => (e (f i)).2)
      refine ⟨fun i => e'.symm (p i,s i),fun i k => ?_⟩
      have same : (e (f i)).1 = (e (f k)).1 ↔ p i = p k := by
        rw [← prev.zero, hp, prev'.zero]
      simp only [stepNumber,apply_symm_apply,same,hp,exchanges,hs]

/-- The two sets of attainable matrices agree at every permitted arity. -/
theorem tuple_iff_of_truncate (a : Numbering π xs z) (a' : Numbering π' ys w) {t L : ℕ}
    (h : truncate L xs = truncate L ys) (le : t ≤ L) (d : Fin t → Fin t → ℕ) :
    (∃ f : Fin t → Ω, ∀ i j, z (f i) (f j) = d i j) ↔
    (∃ g : Fin t → Ψ, ∀ i j, w (g i) (g j) = d i j) := by
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨g,hg⟩ := lift_tuple a a' h le f
    exact ⟨g,fun i j => (hg i j).symm.trans (hf i j)⟩
  rintro ⟨g,hg⟩
  obtain ⟨f,hf⟩ := lift_tuple a' a h.symm le g
  exact ⟨f,fun i j => (hf i j).symm.trans (hg i j)⟩

/-- Strict inequality is needed. Equality leaves the option to enlarge
the alphabet of this level. -/
theorem eq_of_truncate {L : ℕ} (small : ∀ p ∈ xs, p.1 < L*p.2)
    (h : truncate L xs = truncate L ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa [truncate] using h.symm
  | cons p xs ih =>
    rcases ys with _|⟨⟨n,j⟩,ys⟩
    · simp [truncate] at h
    rcases p with ⟨m,k⟩
    obtain ⟨lt,tail⟩ := List.forall_mem_cons.mp small
    simp only [truncate,List.map_cons,List.cons.injEq,Prod.mk.injEq] at h
    obtain ⟨⟨size,rfl⟩,rest⟩ := h
    have eq := ih tail rest
    change m < L*k at lt
    have mn : m = n := by omega
    rw [eq,mn]

/-- When L disjoint j-subsets fit at one level, increasing its
alphabet size by one preserves the truncation. -/
theorem truncate_alternative {L : ℕ} (valid : ∀ p ∈ xs, 1 ≤ p.2 ∧ 2*p.2 ≤ p.1)
    (large : ∃ p ∈ xs, L*p.2 ≤ p.1) :
    ∃ ys ≠ xs, (∀ p ∈ ys, 1 ≤ p.2 ∧ 2*p.2 ≤ p.1) ∧ truncate L xs = truncate L ys := by
  obtain ⟨⟨n,j⟩,mem,ge⟩ := large
  obtain ⟨left,right,rfl⟩ := List.append_of_mem mem
  refine ⟨left ++ (n+1,j)::right,by simp,?_,?_⟩
  · simp only [List.forall_mem_append,List.forall_mem_cons] at valid ⊢
    exact ⟨valid.1,⟨valid.2.1.1,Nat.le_succ_of_le valid.2.1.2⟩,valid.2.2⟩
  change L*j ≤ n at ge
  simp [truncate,min_eq_right ge,min_eq_right (Nat.le_succ_of_le ge)]

/-- The least L such that no alphabet size can be increased without
changing its truncated value. This describes truncation of lists. The
value zero on the empty list makes no claim about the ability of
zero-tuples to distinguish the one-point action. -/
def neededArity : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (n,j)::xs => max (n / j + 1) (neededArity xs)

theorem neededArity_le_iff (valid : ∀ p ∈ xs, 1 ≤ p.2 ∧ 2*p.2 ≤ p.1) (L : ℕ) :
    neededArity xs ≤ L ↔ ∀ p ∈ xs, p.1 < L*p.2 := by
  induction xs with
  | nil => simp [neededArity]
  | cons p xs ih =>
    rcases p with ⟨n,j⟩
    obtain ⟨⟨lo,_⟩,tail⟩ := List.forall_mem_cons.mp valid
    rw [neededArity,max_le_iff,ih tail,List.forall_mem_cons]
    have h : L ≤ n / j ↔ L*j ≤ n := Nat.le_div_iff_mul_le lo
    exact and_congr_left' (show n / j + 1 ≤ L ↔ n < L*j by omega)

theorem lt_neededArity_iff (valid : ∀ p ∈ xs, 1 ≤ p.2 ∧ 2*p.2 ≤ p.1) (L : ℕ) :
    L < neededArity xs ↔ ∃ p ∈ xs, L*p.2 ≤ p.1 := by
  rw [← not_le, neededArity_le_iff valid]
  push Not
  rfl

theorem three_le_neededArity (valid : ∀ p ∈ xs, 1 ≤ p.2 ∧ 2*p.2 ≤ p.1)
    (ne : xs ≠ []) : 3 ≤ neededArity xs := by
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil xs ne
  exact (lt_neededArity_iff valid 2).mpr ⟨p,hp,(valid p hp).2⟩

theorem truncate_unique_iff (valid : ∀ p ∈ xs, 1 ≤ p.2 ∧ 2*p.2 ≤ p.1) (L : ℕ) :
    (∀ ys, (∀ p ∈ ys, 1 ≤ p.2 ∧ 2*p.2 ≤ p.1) →
      truncate L xs = truncate L ys → xs = ys) ↔ neededArity xs ≤ L := by
  constructor
  · intro unique
    by_contra! lt
    obtain ⟨ys,ne,good,eq⟩ := truncate_alternative valid ((lt_neededArity_iff valid L).mp lt)
    exact ne (unique ys good eq).symm
  exact fun le _ _ => eq_of_truncate ((neededArity_le_iff valid L).mp le)

end ThreePlane.Exchange.Wreath.Local
