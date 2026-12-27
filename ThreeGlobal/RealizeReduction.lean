module

public import ThreeGlobal.ExchangeDecrease

/-!
# A same-kernel realization with complete nearest components

Minimize the degree among positive balanced problems on the same arrows
with the same kernel. The noncomplete decrease then rules out every
missing edge. The original permutation representation may have larger
degree, so the conclusion concerns the abstract image and its kernel.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open ThreePlane.Pair ThreePlane.Profile Equiv

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] [Fintype ι]
  [CharZero K] [IsAlgClosed K] [IsAlgClosed L] {n : ℕ}
  {ar : ι → Arrows n L} {r : VectorZ ι n}

/-- A complete-component representative of minimal degree for a
nontrivial permutation image. -/
theorem Problem.clique_representative (q : Problem K ar r) [Nontrivial (Fiber ar r)] :
    ∃ z b t, ∃ f : Fiber ar z → Fiber ar t,
      Problem K ar z ∧ Nat.card (Fiber ar z) ≤ Nat.card (Fiber ar r) ∧
      (∀ g, action K ar r g = 1 ↔ action K ar z g = 1) ∧
      Minimum ar z b ∧ (∀ X : Fiber ar z, ¬ Missing b X) ∧
      CliqueMap K ar z b t f ∧ Nat.card (Fiber ar t) < Nat.card (Fiber ar z) ∧
      (∀ u, Problem K ar u → 0 < Nat.card (Fiber ar u) →
        (∀ g, action K ar r g = 1 ↔ action K ar u g = 1) →
        Nat.card (Fiber ar z) ≤ Nat.card (Fiber ar u)) := by
  classical
  let realizes (d : ℕ) := ∃ z, Problem K ar z ∧ 0 < Nat.card (Fiber ar z) ∧
    (∀ g, action K ar r g = 1 ↔ action K ar z g = 1) ∧ Nat.card (Fiber ar z) = d
  have here : realizes (Nat.card (Fiber ar r)) :=
    ⟨r,q,Nat.card_pos_iff.mpr ⟨inferInstance,q.finite⟩,fun _ => Iff.rfl,rfl⟩
  have start : ∃ d, realizes d := ⟨_,here⟩
  obtain ⟨z,p,pos,same,hz⟩ := Nat.find_spec start
  have nt : Nontrivial (Fiber ar z) := by
    by_contra bad
    have := not_nontrivial_iff_subsingleton.mp bad
    obtain ⟨x,y,ne⟩ := exists_pair_ne (Fiber ar r)
    obtain ⟨g,hg⟩ := q.orbit x y
    have eq := (same g).mpr (Perm.ext fun _ => Subsingleton.elim _ _)
    rw [eq,Perm.one_apply] at hg
    exact ne hg
  obtain ⟨b,m⟩ := p.minimum
  have complete (X : Fiber ar z) : ¬Missing b X := by
    intro nc
    obtain ⟨u,t,hu,lt,ker⟩ := p.noncomplete_drop m nc
    exact Nat.find_min start (lt.trans_eq hz) ⟨u,t,hu,fun g => (same g).trans (ker g),rfl⟩
  obtain ⟨⟨X⟩,_⟩ := Nat.card_pos_iff.mp pos
  obtain ⟨t,f,c⟩ := p.complete_drop m (complete X)
  exact ⟨z,b,t,f,p,hz.trans_le (Nat.find_min' start here),same,m,complete,c,c.smaller p m,
    fun u pu hu ku => hz.trans_le (Nat.find_min' start ⟨u,pu,hu,ku,rfl⟩)⟩

end ThreePlane.Exchange
