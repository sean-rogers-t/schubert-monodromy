module

public import ThreeGlobal.ExchangeLocalMonodromy
public import ThreeGlobal.ExchangeDegreeWindow
public import ThreeGlobal.ExchangeDegreeSharp
public import ThreeGlobal.ExchangeNumericSupport

/-!
# Sharp recovery at known degree

* `Local.atDegree_iff_limit` and `Local.atDegree_iff_factors` are the exact
  uniform obstruction for ordinal distance supports.
* `Local.numeric_unique` and `Local.sharp_examples` give the same cutoff
  for numerical distance supports whenever at least two positions are
  observed. The examples preserve all prescribed-row meet ranks too.
* `LocalTests.byDegreeWindow` computes the degree from the raw partitions,
  then uses that degree's optimal uniform observation budget.
-/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

open Equiv

variable {d L : ℕ}

theorem numeric_unique {G H Ω Ψ : Type} [Group G] [Group H]
    {π : G →* Perm Ω} {ρ : H →* Perm Ψ} {xs ys : List (ℕ × ℕ)}
    {z : Ω → Ω → ℕ} {w : Ψ → Ψ → ℕ} {r : Ω → Ω → ℤ} {s : Ψ → Ψ → ℤ}
    (a : OrderedNumbers π xs r z) (b : OrderedNumbers ρ ys s w)
    (hd : 1 ≤ d) (one : Nat.card Ω = d) (two : Nat.card Ψ = d)
    (enough : degreeLimit d ≤ L) (same : SameNumeric L r s) :
    xs = ys ∧ ∃ e, SameAction π ρ e :=
  unique_of_no_factor a.1 b.1 hd one two
    (mt (factor_iff_limit hd).mp (not_lt.mpr enough)) (same.support a b)

theorem sharp_examples (hd : 1 ≤ d) (lo : 2 ≤ L) :
    L < degreeLimit d ↔
      ∃ A B, L ≤ A ∧ A < B ∧ d = A*B ∧
        ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K], SwapData K A B := by
  rw [degreeLimit_large hd lo]
  constructor
  · rintro ⟨A,B,a,b,e⟩
    exact ⟨A,B,a,b,e,fun K _ _ _ => swap_data K (lo.trans a) b⟩
  rintro ⟨A,B,a,b,e,_⟩
  exact ⟨A,B,a,b,e⟩

end ThreePlane.Exchange.Wreath.Local
