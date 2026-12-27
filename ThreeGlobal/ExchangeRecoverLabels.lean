module

public import ThreeGlobal.ExchangeRecoverClassify

/-!
# Labels for all ordered-pair orbits

Each off-diagonal orbit in the current fiber is labeled by a proper
intersection size. Every other pair keeps its orbit on the base.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Finset Letters
open scoped Classical

variable {G Q Ω I Λ : Type} [Group G] [Group Q] {π : G →* Perm Ω}
  {q : Q →* Perm I} {j : ℕ} {d : Ω ≃ I × Subsets Λ j}

def allPairs (π : G →* Perm Ω) : Setoid (Ω × Ω) :=
  (pairPartition π ⊤).comap (fun x => ⟨x,trivial⟩)

def rankAll (π : G →* Perm Ω) : ℕ := Nat.card (Quotient (allPairs π))

theorem pairRank_top (π : G →* Perm Ω) : pairRank π ⊤ = rankAll π := by
  let e : Inside (⊤ : Setoid Ω) ≃ Ω × Ω :=
    ⟨Subtype.val,fun x => ⟨x,trivial⟩,fun _ => rfl,fun _ => rfl⟩
  exact Nat.card_congr (Quotient.congr e (fun _ _ => Iff.rfl))

namespace PairLabel

def internal (d : Ω ≃ I × Subsets Λ j) (p : Ω × Ω) : Prop :=
  (fibers d).r p.1 p.2 ∧ p.1 ≠ p.2

theorem preserves (s : Exact π q (subsetAction Λ j) d ⊥) {p u : Ω × Ω}
    (h : (allPairs π).r p u) : internal d p ↔ internal d u := by
  obtain ⟨g,h₁,h₂⟩ := h
  have inv : Invariant π (fibers d) := s.transport.projects.pull (invariant_bot _)
  rw [internal,internal,← h₁,← h₂,inv g,(π g).injective.ne_iff]

variable [DecidableEq Λ]

theorem proper {p : Ω × Ω} (h : internal d p) :
    ((d p.1).2.val ∩ (d p.2).2.val).card < j := by
  by_contra! bound
  have l := eq_of_subset_of_card_le inter_subset_left ((d p.1).2.prop.le.trans bound)
  have r := eq_of_subset_of_card_le inter_subset_right ((d p.2).2.prop.le.trans bound)
  exact h.2 (d.injective (Prod.ext (fibers_iff.mp h.1) (Subtype.ext (l.symm.trans r))))

def code (d : Ω ≃ I × Subsets Λ j) (q : Q →* Perm I) (p : Ω × Ω) :
    Fin j ⊕ Quotient (allPairs q) :=
  if h : internal d p then .inl ⟨_,proper h⟩
  else .inr (Quotient.mk _ ((d p.1).1,(d p.2).1))

omit [DecidableEq Λ] in
theorem external {p u : Ω × Ω} (s : Exact π q (subsetAction Λ j) d ⊥)
    (trans : ∀ i k, ∃ δ, q δ i = k) (hp : ¬internal d p) (hu : ¬internal d u) :
    (allPairs π).r p u ↔
    (allPairs q).r ((d p.1).1,(d p.2).1) ((d u.1).1,(d u.2).1) := by
  by_cases a : (fibers d).r p.1 p.2
  · have b : p.1 = p.2 := Classical.byContradiction fun n => hp ⟨a,n⟩
    constructor
    · rintro ⟨g,h₁,h₂⟩
      obtain ⟨δ,σ,_,hg⟩ := s.forward g
      exact ⟨δ,(hg.first p.1).symm.trans (congrArg (fun x => (d x).1) h₁),
        (hg.first p.2).symm.trans (congrArg (fun x => (d x).1) h₂)⟩
    rintro ⟨δ,h₁,h₂⟩
    have c : (fibers d).r u.1 u.2 :=
      fibers_iff.mpr (h₁.symm.trans ((congrArg (q δ) (fibers_iff.mp a)).trans h₂))
    have l : u.1 = u.2 := Classical.byContradiction fun n => hu ⟨c,n⟩
    obtain ⟨t,ht⟩ := subset_transitive (d p.1).2 (d u.1).2
    exact (s.siblings trans a c).mpr
      ⟨t,ht,by rw [← b,← l]; exact ht⟩
  exact s.different subset_transitive a

variable [Fintype Λ]

theorem code_iff (s : Exact π q (subsetAction Λ j) d ⊥)
    (trans : ∀ i k, ∃ δ, q δ i = k) (p u : Ω × Ω) :
    (allPairs π).r p u ↔ code d q p = code d q u := by
  rw [code,code]
  split <;> split
  · rename_i a b
    rw [Sum.inl.injEq,Fin.ext_iff]
    exact s.intersection_iff trans a.1 b.1
  · rename_i a b
    exact iff_of_false (fun h => b ((preserves s h).mp a)) (by simp)
  · rename_i a b
    exact iff_of_false (fun h => a ((preserves s h).mpr b)) (by simp)
  rename_i a b
  rw [Sum.inr.injEq,Quotient.eq]
  exact external s trans a b

end PairLabel

end ThreePlane.Exchange.Wreath
