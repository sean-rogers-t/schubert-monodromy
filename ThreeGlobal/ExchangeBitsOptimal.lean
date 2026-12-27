module

public import ThreeGlobal.ExchangeBitsData

/-!
# Optimal number of additional triple ranks
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Wreath

open Equiv Letters Finset
open scoped Classical

variable {G Q H Ω Ψ I J Λ : Type} [Group G] [Group Q] [Group H]
  {π : G →* Perm Ω} {ρ : H →* Perm Ψ} {q : Q →* Perm I}
  {z : Ω → Ω → ℕ} {w : I → I → ℕ} {xs : List (ℕ × ℕ)}
  {B C : Type} {j : ℕ} {e : Ω ≃ I × Subsets Λ j}

open Module

variable {E : Type} [Field E] {n : ℕ} (V : Ω → Submodule E (Fin n → E))

/-- With all pair dimensions known, the listed triples detect membership
of a given permutation by comparing its answers to the original ranks. -/
def Detects (π : G →* Perm Ω) (S : Finset (Tests Ω)) : Prop :=
  ∀ σ : Perm Ω, (∃ g, π g = σ) ↔
    σ ∈ pairRanks V ∧ ∀ t ∈ S, query V σ t = query V 1 t

/-- A single list resolves all cosets, and no shorter list suffices
even to detect agreement with the identity. -/
def SharpTests (π : G →* Perm Ω) (m : ℕ) : Prop :=
  (∃ S : Finset (Tests Ω), S.card = m ∧ (∀ t ∈ S, equilateral V t) ∧ Detects V π S ∧
    ∀ u v : pairRanks V, (∀ t ∈ S, replyAt V t u = replyAt V t v) ↔
      ∃ g, ∀ x, π g (u.val x) = v.val x) ∧
  (∀ U : Finset (Tests Ω), Detects V π U → m ≤ U.card)

namespace BitTable

variable {V} {f : pairRanks V → B → Bool}

theorem id_test (h : BitTable V π f) (u : pairRanks V) :
    f u = f 1 ↔ ∃ g, π g = u.val := by
  rw [eq_comm,h.fibers]
  exact exists_congr (fun g => ⟨fun eq => Perm.ext eq,fun eq x => DFunLike.congr_fun eq x⟩)

theorem optimal [Finite B] (h : BitTable V π f)
    (sub : π.range ≤ pairRanks V) : SharpTests V π (Nat.card B) := by
  obtain ⟨S,size,good,sep⟩ := optimal_tests h.onto h.one h.detects
  constructor
  · refine ⟨S,size,good,?_,fun u v => (sep u v).trans (h.fibers u v)⟩
    intro σ
    constructor
    · intro eq
      have k : σ ∈ pairRanks V := sub eq
      exact ⟨k,(sep ⟨σ,k⟩ 1).mpr ((h.id_test _).mpr eq)⟩
    rintro ⟨k,a⟩
    exact (h.id_test ⟨σ,k⟩).mp ((sep _ _).mp a)
  intro U ok
  apply test_lower_bound (d₀ := 1) h.onto h.one U
  exact fun u a => (h.id_test _).mpr ((ok u.val).mpr ⟨u.prop,a⟩)

/-- Even adaptive procedures which may select arbitrary triples must
ask at least this many questions on the identity path. -/
theorem adaptive (h : BitTable V π f) {R : Type} (tree : QueryTree (Tests Ω) ℕ R)
    (recognizes : ∀ u : pairRanks V, tree.run (query V u.val) = tree.run (query V 1) →
      ∃ g, π g = u.val) :
    Nat.card B ≤ (tree.path (query V 1)).length :=
  tree.lower_bound (d₀ := 1) h.onto h.one fun u eq =>
    (h.id_test _).mpr (recognizes u eq)

end BitTable

/-- Only the answers to the queries are visible to the decision tree.
It may choose the next triple as a function of all previous answers. -/
def SharpTree (π : G →* Perm Ω) (m : ℕ) : Prop :=
  (∃ (tree : QueryTree (Tests Ω) ℕ Bool) (ts : List (Tests Ω)), ts.length = m ∧
    ts.Nodup ∧ (∀ t ∈ ts, equilateral V t) ∧ (∀ answer, tree.path answer = ts) ∧
    ∀ u : pairRanks V, tree.run (query V u.val) = true ↔ ∃ g, π g = u.val) ∧
  (∀ (R : Type) (tree : QueryTree (Tests Ω) ℕ R),
    (∀ u : pairRanks V, tree.run (query V u.val) = tree.run (query V 1) →
      ∃ g, π g = u.val) → m ≤ (tree.path (query V 1)).length)

end ThreePlane.Exchange.Wreath
