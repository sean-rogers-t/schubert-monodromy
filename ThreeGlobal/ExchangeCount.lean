module

public import ThreeGlobal.ExchangeCountSubsets
public import ThreeGlobal.ProfileRank
public import ThreeGlobal.DualFiber

/-!
# Recovering the two subset parameters from rank and degree

The Schubert pair quotient is classified by central intersection
dimension. In a subset model that same quotient is classified by the
cardinality of an intersection of subsets. Thus the number of centers
determines the subset size, and the positive degree determines the
alphabet size.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Equiv Finset Letters
open ThreePlane.Frame ThreePlane.Profile ThreePlane.Duality

variable {j N : ℕ} {Λ : Type} [Fintype Λ]
    {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ}

/-- Conditional on any model, identify the ordered-pair quotient with
all intersection sizes between zero and j. -/
theorem SameAction.subset_rank {e : ↥(solutions (geometricCell K ι n) a m) ≃ Subsets Λ j}
    (h : SameAction (geometricAction K n m a) (subsetAction Λ j) e)
    (s : Shape a n m) (hn : 2*j ≤ Fintype.card Λ) : (centers s).ncard = j + 1 := by
  classical
  let f : Ordered K n m a → Fin (j+1) :=
    fun p => ⟨((e p.1).val ∩ (e p.2).val).card,
      Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans_eq (e p.1).property)⟩
  have he (x y : Ordered K n m a) : (pairSetoid K s).r x y ↔ f x = f y := by
    rw [Fin.ext_iff]
    exact h.subset_pair x.1 x.2 y.1 y.2
  let g : Quotient (pairSetoid K s) → Fin (j+1) :=
    Quotient.lift f fun x y p => (he x y).mp p
  have hg : Function.Bijective g := by
    constructor
    · intro x y
      exact Quotient.inductionOn₂ x y fun u v h => Quotient.sound ((he u v).mpr h)
    intro t
    obtain ⟨X,Y,ht⟩ := subset_intersection_occurs hn t
    obtain ⟨P,rfl⟩ := e.surjective X
    obtain ⟨Q,rfl⟩ := e.surjective Y
    exact ⟨Quotient.mk _ (P,Q),Fin.ext ht⟩
  rw [← orbit_count K s, Nat.card_congr (Equiv.ofBijective g hg),Nat.card_fin]

/-- Give the precise subset action on a numbered alphabet, along with
its rank and degree. -/
theorem SubsetModel.standard (h : SubsetModel (geometricAction K n m a)) (s : Shape a n m) :
    ∃ j N : ℕ, 1 ≤ j ∧ 2*j ≤ N ∧ (1 < j → 2*j < N) ∧
      (centers s).ncard = j + 1 ∧ genericDegree K n m a = N.choose j ∧
      ∃ e : ↥(solutions (geometricCell K ι n) a m) ≃ Subsets (Fin N) j,
        SameAction (geometricAction K n m a) (subsetAction (Fin N) j) e := by
  obtain ⟨Γ,_,j,hj,hn,hlt,e,he⟩ := h
  obtain ⟨d,hd⟩ := subset_relabel (Fintype.equivFin Γ) j
  exact ⟨j,Fintype.card Γ,hj,hn,hlt,he.subset_rank s hn,subset_degree e,_,he.trans hd⟩

theorem SubsetModel.count (h : SubsetModel (geometricAction K n m a)) (s : Shape a n m) :
    ∃ j N : ℕ, 1 ≤ j ∧ 2*j ≤ N ∧ (1 < j → 2*j < N) ∧
      (centers s).ncard = j + 1 ∧ genericDegree K n m a = N.choose j := by
  obtain ⟨j,N,hj,hn,hlt,hr,hd,_⟩ := h.standard s
  exact ⟨j,N,hj,hn,hlt,hr,hd⟩

private theorem choose_strict {j M N : ℕ} (hj : 1 ≤ j) (hm : j ≤ M) (hlt : M < N) :
    M.choose j < N.choose j := by
  cases j with
  | zero => omega
  | succ j =>
    apply lt_of_lt_of_le _ (Nat.choose_le_choose (j+1) (show M + 1 ≤ N from hlt))
    rw [Nat.choose_succ_succ]
    exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))

/-- The second candidate only has to solve the two numerical equations. -/
theorem subset_parameters_unique {rank degree j N j' N' : ℕ}
    (hj : 1 ≤ j) (hn : j ≤ N)
    (hr : rank = j + 1) (hd : degree = N.choose j)
    (hr' : rank = j' + 1) (hd' : degree = N'.choose j') :
    j = j' ∧ N = N' := by
  have e : j = j' := by omega
  subst j'
  have hn' : j ≤ N' := by
    by_contra! lt
    have := Nat.choose_pos hn
    rw [Nat.choose_eq_zero_of_lt lt] at hd'
    omega
  have he := hd.symm.trans hd'
  exact ⟨rfl,le_antisymm (le_of_not_gt (fun h => (choose_strict hj hn' h).ne he.symm))
    (le_of_not_gt (fun h => (choose_strict hj hn h).ne he))⟩

/-- Any solution of the two count equations recovers the permutation
action on the corresponding numbered alphabet. -/
theorem SubsetModel.recover (h : SubsetModel (geometricAction K n m a)) (s : Shape a n m)
    (hr : (centers s).ncard = j + 1) (hd : genericDegree K n m a = N.choose j) :
    1 ≤ j ∧ 2*j ≤ N ∧ (1 < j → 2*j < N) ∧
      ∃ e : ↥(solutions (geometricCell K ι n) a m) ≃ Subsets (Fin N) j,
        SameAction (geometricAction K n m a) (subsetAction (Fin N) j) e := by
  obtain ⟨t,M,ht,hm,hlt,h1,h2,h3⟩ := h.standard s
  obtain ⟨rfl,rfl⟩ := subset_parameters_unique ht (by omega : t ≤ M) h1 h2 hr hd
  exact ⟨ht,hm,hlt,h3⟩

theorem SubsetModel.count_unique (h : SubsetModel (geometricAction K n m a)) (s : Shape a n m) :
    ∃! p : ℕ × ℕ, (centers s).ncard = p.1 + 1 ∧ genericDegree K n m a = p.2.choose p.1 := by
  obtain ⟨j,N,hj,hn,_,hr,hd⟩ := h.count s
  refine ⟨(j,N),⟨hr,hd⟩,?_⟩
  rintro ⟨j',N'⟩ ⟨hr',hd'⟩
  obtain ⟨e,f⟩ := subset_parameters_unique hj (by omega : j ≤ N) hr hd hr' hd'
  exact Prod.ext e.symm f.symm

end ThreePlane.Exchange
