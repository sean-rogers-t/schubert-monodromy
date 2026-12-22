module

public import Schubert.BKPLocalBox

@[expose] public section

/-! # The adjacent two-row partitions in a transfer of one box -/

noncomputable section
namespace Schubert.KP
open Presentation

variable {k m p q : ℕ}

/-- The partition with first two rows of lengths `p` and `q`. -/
def twoRows (_hk : 2 ≤ k) (hpq : q ≤ p) (hm : p ≤ m) : Shape k m :=
  ⟨fun i => if i.val = 0 then p else if i.val = 1 then q else 0, by
    intro i j hij
    simp only
    split_ifs <;> omega, by
    intro i
    simp only
    split_ifs <;> omega⟩

/-- The ordinary term left by subtracting the two Pieri products. -/
def pair (hk : 2 ≤ k) (hpq : q ≤ p) (hm : p < m) : Shape k m :=
  twoRows hk hpq hm.le

/-- The partition contributing the excess-one term in the same difference. -/
def taller (hk : 2 ≤ k) (hpq : q ≤ p) (hm : p < m) : Shape k m :=
  twoRows hk (hpq.trans (Nat.le_succ p)) hm

theorem pair_box (hk : 2 ≤ k) (hpq : q ≤ p) (hm : p < m) :
    Local.Box (pair hk hpq hm) (taller hk hpq hm) ⟨0, by omega⟩ := by
  intro i
  simp only [pair,taller,twoRows,Local.delta,Fin.ext_iff]
  split_ifs <;> omega

end Schubert.KP
