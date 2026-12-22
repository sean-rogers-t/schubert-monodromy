module

public import Schubert.PairBudget
public import Schubert.PairRecover
public import Schubert.PairChange

@[expose] public section

/-!
# Generic ordered pairs have one common system of coordinates

Shared marks are precisely the maximal conditions. The graph difference
has the largest permitted rank. Every admissible pivot choice is valid
on every ordered pair of distinct lifts of a transcendence basis.
-/

noncomputable section
namespace Schubert.Pair
open FrameMap Matrix

universe u

variable {k K α β ι : Type u} [Field k] [Field K] [Algebra k K]
  [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

structure Sizes (α β : Type u) [Fintype α] [Fintype β] (a : ι → ℕ) : Prop where
  hk : 0 < Fintype.card α
  hm : 0 < Fintype.card β
  cap : ∀ i, a i ≤ Fintype.card β
  total : ∑ i, a i = Fintype.card α * Fintype.card β

variable [DecidableEq α] {z w z' w' : SFrame K α β a}
  {J : Finset α} {S : Finset ι} {p : Pivot β a S}

theorem exists_chart (same : forget z = forget w) :
    ∃ (J : Finset α) (S : Finset ι) (p : Pivot β a S), Nonempty (Chart z w J S p) := by
  classical
  obtain ⟨J,U,hU⟩ := exists_factor (w.1.1 - z.1.1)
  let S := Finset.univ.filter fun i => z.1.2 i - w.1.2 i = 0
  have mem (i : ι) : i ∈ S ↔ z.1.2 i - w.1.2 i = 0 := by simp [S]
  have nonzero (i : Rest S) : ∃ j, (z.1.2 i.val - w.1.2 i.val) j ≠ 0 := by
    by_contra! hz
    exact i.property ((mem i.val).mpr (funext hz))
  choose p hp using nonzero
  exact ⟨J,S,p,⟨⟨U,hU,same,fun i => (mem i).mp,hp⟩⟩⟩

namespace Chart

variable (c : Chart z w J S p) (size : Sizes α β a)
  (hy : IsTranscendenceBasis k (values z)) (ne : w.1.1 ≠ z.1.1)

include c size hy ne in
theorem generic [CharZero K] :
    IsTranscendenceBasis k c.parameters ∧
    (∀ i, i ∈ S ↔ a i = Fintype.card β) ∧
    J.card = min (Fintype.card α - S.card) (Fintype.card β) := by
  classical
  obtain ⟨e⟩ := Augmented.exists_equiv a size.cap size.total
  have hw : AlgebraicIndependent k (values w) := by
    rw [values,← c.same]
    exact hy.1
  have pos := Boundary.basis_marks size.hk w (independent_entries e w hw)
  have hs := c.shared_count_le pos (card_inputs size.hm size.cap size.total) ne
  have hr := c.factor.card_le
  have count := slot_count J S p size.cap size.total hs hr
  have dim : Nat.card (TgtIdx α β a) = Nat.card (SrcIdx α β a) := by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,sizes_eq e]
  obtain ⟨low,ind⟩ := parameter_bound c.parameters hy
    (fun _ _ f g h => Agree.target (c:=c) (d:=c) (f:=f) (g:=g) h)
  have sum : (∑ i : S, (Fintype.card β - a i.val)) = 0 := by omega
  have prod : (Fintype.card α - J.card - S.card) * (Fintype.card β - J.card) = 0 := by omega
  refine ⟨ind (by omega),?_,?_⟩
  · intro i
    constructor
    · intro hi
      have e := Finset.sum_eq_zero_iff.mp sum ⟨i,hi⟩ (Finset.mem_univ _)
      exact le_antisymm (size.cap i) (Nat.sub_eq_zero_iff_le.mp e)
    · intro h
      by_contra hn
      have hp : 0 < Fintype.card β - a i := Fin.pos (p ⟨i,hn⟩)
      omega
  · rcases Nat.mul_eq_zero.mp prod with left | right <;> omega

omit [Fintype ι] in
theorem change (c : Chart z w J S p) (hind : AlgebraicIndependent k c.parameters)
    (I : Finset α) (eq : I.card = J.card) (q : Pivot β a S) :
    Nonempty (Chart z w I S q) := by
  let pick : J × Rest J → Slots J S p := fun t => .inr (.inr (.inl t))
  have ind := hind.comp pick (by intro x y h; simpa [pick] using h)
  obtain ⟨V,hV⟩ := c.factor.change (k:=k) ind I eq
  refine ⟨⟨V,hV,c.same,c.shared,fun i => ?_⟩⟩
  exact hind.ne_zero (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i,q i⟩)))))))

end Chart

theorem common_chart [CharZero K] (size : Sizes α β a)
    (hy : IsTranscendenceBasis k (values z)) (hy' : IsTranscendenceBasis k (values z'))
    (same : forget z = forget w) (same' : forget z' = forget w')
    (ne : w.1.1 ≠ z.1.1) (ne' : w'.1.1 ≠ z'.1.1) :
    ∃ (J : Finset α) (S : Finset ι) (p : Pivot β a S)
      (c : Chart z w J S p) (d : Chart z' w' J S p),
      IsTranscendenceBasis k c.parameters ∧ IsTranscendenceBasis k d.parameters := by
  obtain ⟨J,S,p,⟨c⟩⟩ := exists_chart same
  obtain ⟨I,T,q,⟨d⟩⟩ := exists_chart same'
  obtain ⟨hc,hs,hj⟩ := c.generic size hy ne
  obtain ⟨hd,ht,hi⟩ := d.generic size hy' ne'
  have : T = S := Finset.ext fun i => (ht i).trans (hs i).symm
  subst T
  obtain ⟨d'⟩ := d.change hd.1 J (hj.trans hi.symm) p
  exact ⟨J,S,p,c,d',hc,(d'.generic size hy' ne').1⟩

end Schubert.Pair
