module

public import ThreeGlobal.ExchangeCompressScan

/-!
# Decoding a reduced tower and a two-adic valuation

Validate the expanded levels, compute their degree and order valuation,
then consume the loss. Excess valuations and unattainable losses are
rejected. The correctness statements quantify over all input lists and
all natural numbers.
-/

@[expose] public section

namespace ThreePlane.Exchange.Wreath

open Compression

variable {xs ys : List (ℕ × ℕ)} {v : ℕ}

/-- Recover an admissible tower from its expansion and the valuation
at two of the original permutation-image order. -/
def compress (ys : List (ℕ × ℕ)) (v : ℕ) : Option (List (ℕ × ℕ)) :=
  if (∀ k ∈ ys, 1 ≤ k.2 ∧ 2*k.2 ≤ k.1) ∧ (4,2) ∉ ys then
    let s := towerStats ys
    if v ≤ s.2 then scan ys s.1 (s.2-v) [] else none
  else none

theorem compress_expandSix (hx : ∀ k ∈ xs, 1 ≤ k.2 ∧ 2*k.2 ≤ k.1) :
    compress (expandSix xs) ((towerOrder xs).factorization 2) = some xs := by
  rw [compress,ite_eq_left ⟨(expandSix_parameters _).mpr hx,expandSix_reduced _⟩,
    towerStats_eq,twos_expand,expandSix_degree]
  dsimp only
  rw [ite_eq_left (Nat.le_add_left _ _),Nat.add_sub_cancel,scan_complete hx]
  rfl

theorem compress_eq_some_iff :
    compress ys v = some xs ↔
      (∀ k ∈ xs, 1 ≤ k.2 ∧ 2*k.2 ≤ k.1) ∧
      expandSix xs = ys ∧ (towerOrder xs).factorization 2 = v := by
  constructor
  · intro h
    rw [compress,towerStats_eq] at h
    dsimp only at h
    split at h
    · rename_i input
      split at h
      · rename_i le
        obtain ⟨zs,eq,loss,res⟩ := scan_sound input.1 input.2 h
        change zs = xs at res
        subst zs
        refine ⟨(expandSix_parameters xs).mp (eq.symm ▸ input.1),eq,?_⟩
        have val := twos_expand xs
        rw [eq] at val
        omega
      contradiction
    contradiction
  rintro ⟨hx,rfl,rfl⟩
  exact compress_expandSix hx

theorem compress_eq_none_iff :
    compress ys v = none ↔
      ¬ ∃ xs, (∀ k ∈ xs, 1 ≤ k.2 ∧ 2*k.2 ≤ k.1) ∧
        expandSix xs = ys ∧ (towerOrder xs).factorization 2 = v := by
  simp only [← compress_eq_some_iff]
  cases compress ys v <;> simp

theorem twos_separate (hx : ∀ k ∈ xs, 1 ≤ k.2 ∧ 2*k.2 ≤ k.1)
    (hy : ∀ k ∈ ys, 1 ≤ k.2 ∧ 2*k.2 ≤ k.1) (eq : expandSix xs = expandSix ys)
    (twos : (towerOrder xs).factorization 2 = (towerOrder ys).factorization 2) : xs = ys := by
  apply Option.some.inj
  rw [← compress_expandSix hx,← compress_expandSix hy,eq,twos]

end ThreePlane.Exchange.Wreath
