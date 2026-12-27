module

public import ThreeGlobal.ExchangePrimitive
public import ThreeGlobal.ExchangePair

/-!
# Converse on the group side and the general packet orbital criterion

This converse identifies which subset actions are primitive. Constructing
Schubert inputs that realize all these actions is a separate assertion.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open Letters Equiv

theorem primitive_two {G Ω : Type*} [Group G] {π : G →* Perm Ω}
    [Fintype Ω] (h : Fintype.card Ω ≤ 2) : Primitive π := by
  classical
  intro B _
  by_cases s : ∀ P Q, B.r P Q → P = Q
  · exact .inl s
  right
  push Not at s
  obtain ⟨X,Y,hxy,ne⟩ := s
  have all : ({X,Y} : Finset Ω) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simpa [ne] using h
  have cover (Z : Ω) : Z = X ∨ Z = Y := by
    have : Z ∈ ({X,Y} : Finset Ω) := by rw [all]; exact Finset.mem_univ _
    simpa using this
  have rel (Z : Ω) : B.r X Z := by
    rcases cover Z with rfl | rfl
    · exact B.refl _
    · exact hxy
  exact fun A C => B.trans (B.symm (rel A)) (rel C)

theorem SubsetModel.primitive {G Ω : Type*} [Group G] {π : G →* Perm Ω}
    (m : SubsetModel π) : Primitive π := by
  obtain ⟨Λ,_,j,hj,hn,hs,e,h⟩ := m
  apply h.symm.primitive
  rcases hn.eq_or_lt with hm | hl
  · have : j = 1 := by
      by_contra ne
      exact (hs (by omega)).ne hm
    subst j
    apply primitive_two
    rw [Fintype.card_finset_len, ← hm]
    decide
  exact subsetAction_primitive hl

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}


variable [Fintype ι] [CharZero K] [IsAlgClosed L]

theorem Problem.orbital (q : Problem K ar r) (b : VectorZ ι n) : Orbital K ar r b :=
  fun X Y U V e f => q.pair_transitive X Y U V (Eq.trans e (Eq.symm f))

theorem Problem.primitive_model [IsAlgClosed K] (q : Problem K ar r)
    (p : Primitive (action K ar r)) (nt : ¬ ThreePlane.Cover.Twice (action K ar r)) :
    SubsetModel (action K ar r) := by
  have hn : Nontrivial (Fiber ar r) := by
    by_contra h
    let := not_nontrivial_iff_subsingleton.mp h
    exact nt (fun X Y _ _ ne _ => (ne (Subsingleton.elim X Y)).elim)
  obtain ⟨b,m⟩ := q.minimum
  exact q.model m (q.orbital b) p nt

end ThreePlane.Exchange
