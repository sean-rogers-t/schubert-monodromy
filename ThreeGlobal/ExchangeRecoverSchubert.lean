module

public import ThreeGlobal.ExchangeRecoverRank
public import ThreeGlobal.ExchangeRecoverRead
public import ThreeGlobal.ExchangeRecoverAmbiguity
public import ThreeGlobal.ProfileFew
public import ThreeGlobal.UniformRealization

/-!
# Reading full towers in Schubert incidence

The numerical restrictions use a given full permutation presentation.
Realization of all lists and the six-point obstruction use the existing
converse theorem only, independently of the forward classification.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv ThreePlane.Frame ThreePlane.Bridge ThreePlane.Profile ThreePlane.Duality Realize

variable {K ι : Type} [Field K] [CharZero K] [Fintype ι] {n m k : ℕ}
  {a : ι → Fin k → ℕ} {xs : List (ℕ × ℕ)}

theorem Tower.central_count (t : Tower (geometricAction K n m a) xs) (s : Shape a n m) :
    (centers s).ncard = offDiagonal xs + 1 :=
  (Profile.orbit_count K s).symm.trans t.rank

theorem Tower.profile_bound (t : Tower (geometricAction K n m a) xs) (s : Shape a n m) :
    2 * offDiagonal xs ≤ min k m ∧
      (Fintype.card ι ≤ 3 → 3 * offDiagonal xs ≤ min k m) := by
  have c := t.central_count s
  have h := Profile.rank_bound s
  refine ⟨by omega,fun f => ?_⟩
  have := Profile.rank_bound_three s f
  omega

theorem incidence_tower_iff (K : Type) [Field K] [CharZero K] (s : Shape a n m) :
    Tower (incidenceAction K n m a) xs ↔ Tower (geometricAction K n m a) xs := by
  have p : SameAction (incidenceAction K n m a) (geometricAction K n m a)
      (fieldLifts (generic_rows K n m a) s.size) :=
    SameAction.of_equivariant (incidence_equivariant K a s.size)
  exact ⟨fun t => t.transfer p,fun t => t.transfer p.symm⟩

theorem realize_list (h : ∀ z ∈ xs, 1 ≤ z.2 ∧ 2*z.2 ≤ z.1) :
    ∃ ι : Type, ∃ (_ : Fintype ι) (n m k : ℕ) (a : ι → Fin k → ℕ),
      Shape a n m ∧ 0 < k ∧ 0 < m ∧ (∀ i, ∃ t, 0 < a i t) ∧
      ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
        Tower (geometricAction K n m a) xs ∧ Tower (incidenceAction K n m a) xs := by
  obtain ⟨_,_,_,_,t⟩ := tower_exists xs h
  obtain ⟨ι,_,n,m,k,a,s,hk,hm,hp,all⟩ := realize_both t.full
  refine ⟨ι,inferInstance,n,m,k,a,s,hk,hm,hp,fun K _ _ _ => ?_⟩
  obtain ⟨⟨_,u⟩,⟨_,v⟩⟩ := all K
  exact ⟨t.transfer u.symm,t.transfer v.symm⟩

/-- Both ambiguous actions occur for ordinary Schubert problems,
uniformly over algebraically closed fields of characteristic zero. -/
theorem Six.realizable :
    Uniform Six.letterAction ∧ Uniform Six.pairAction ∧
    PairData Six.letterAction Six.pairAction Six.code ∧
    (∀ S, Invariant Six.letterAction (S.comap Six.code) ↔ Invariant Six.pairAction S) ∧
    ¬∃ e, SameAction Six.letterAction Six.pairAction e :=
  ⟨realize_uniform Six.letters.full,realize_uniform Six.pairs.full,
    Six.orbitals,Six.orbitals.invariant_iff,Six.incompatible⟩

end ThreePlane.Exchange.Wreath
