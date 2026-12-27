module

public import ThreeGlobal.Group
public import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section

namespace ThreePlane.Moving

open Equiv

variable {X Y : Type}

/-- An involution with exactly `b` disjoint transpositions. -/
def Pairs (σ : Perm X) (b : ℕ) : Prop :=
  σ ^ 2 = 1 ∧ Nat.card {u // σ u ≠ u} = 2 * b

/-- Each two-element fiber contributes two moved points and a loss of one.
Singleton fibers contribute to neither count. -/
theorem pairs_of_quotient [Finite X] (q : X → Y) (hq : Function.Surjective q) (σ : Perm X)
    (h : ∀ u v, q u = q v ↔ u = v ∨ σ u = v) :
    Pairs σ (Nat.card X - Nat.card Y) := by
  classical
  have hh (u : X) : σ (σ u) = u := by
    have eq := (h u (σ u)).mpr (Or.inr rfl)
    exact ((h (σ u) u).mp eq.symm).elim (fun e => (congrArg σ e).trans e) id
  refine ⟨Perm.ext fun u => by rw [pow_two, Perm.mul_apply, Perm.one_apply, hh], ?_⟩
  let := Fintype.ofFinite X
  have := Finite.of_surjective q hq
  let := Fintype.ofFinite Y
  let T := Finset.univ.filter (fun u => σ u ≠ u)
  have count (y : Y) : (T.filter (fun x => q x = y)).card + 2 =
      2 * (Finset.univ.filter (fun x => q x = y)).card := by
    obtain ⟨u, rfl⟩ := hq y
    have fib : Finset.univ.filter (fun x => q x = q u) = {u, σ u} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rw [eq_comm, h, eq_comm (a := u), eq_comm (a := σ u)]
    unfold T
    rw [Finset.filter_comm, fib]
    by_cases e : σ u = u
    · simp [e]
    · rw [Finset.filter_true_of_mem, Finset.card_pair (Ne.symm e)]
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact e
      rw [Finset.mem_singleton.mp hv, hh]
      exact Ne.symm e
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun y _ => count y)
  have mc (s : Finset X) : Set.MapsTo q (s : Set X) (Finset.univ : Finset Y) :=
    fun _ _ => Finset.mem_univ _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_eq_sum_card_fiberwise (mc T),
    ← Finset.card_eq_sum_card_fiberwise (mc Finset.univ), Finset.sum_const, smul_eq_mul,
    Finset.card_univ, Finset.card_univ] at total
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  change T.card = 2 * _
  omega

namespace Pairs

variable {σ : Perm X} {τ : Perm Y} {b : ℕ}

/-- Equivariant relabelling preserves the number of transpositions. -/
theorem transfer (h : Pairs σ b) (e : X ≃ Y) (he : ∀ x, e (σ x) = τ (e x)) : Pairs τ b := by
  refine ⟨Perm.ext fun y => ?_, Eq.trans ?_ h.2⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    rw [pow_two, Perm.mul_apply, ← he, ← he, ← Perm.mul_apply, ← pow_two, h.1,
      Perm.one_apply, Perm.one_apply]
  · apply Nat.card_congr
    exact (e.subtypeEquiv fun x => by simp only [← he, ne_eq, e.injective.eq_iff]).symm

theorem sign [Fintype X] [DecidableEq X] (h : Pairs σ b) : Perm.sign σ = (-1) ^ b := by
  have c := h.2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun x => σ x = x)] at c
  change Fintype.card X - Fintype.card (Function.fixedPoints σ) = 2 * b at c
  rw [Perm.sign_of_pow_two_eq_one h.1, c, Nat.mul_div_cancel_left _ zero_lt_two]

theorem one [Finite X] [DecidableEq X] (h : Pairs σ 1) : σ.IsSwap := by
  let := Fintype.ofFinite X
  have c := h.2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, mul_one] at c
  exact Perm.card_supportFinset_eq_two.mp c

theorem one_witness [Finite X] (h : Pairs σ 1) :
    ∃ u v, u ≠ v ∧ σ u = v ∧ σ v = u ∧ ∀ z, z ≠ u → z ≠ v → σ z = z := by
  classical
  obtain ⟨u, v, huv, e⟩ := h.one
  exact ⟨u, v, huv, eq_swap_iff.mp e⟩

end Pairs

end ThreePlane.Moving
