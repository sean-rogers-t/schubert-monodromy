module

public import ThreeGlobal.ProfileCentral
public import ThreeGlobal.ProfileArithmetic

/-!
# Permutation rank from the inputs

The quotient of the ordered pairs by simultaneous action is in bijection
with a finite set of natural numbers defined by integer determinants.
The difference estimate gives a uniform upper bound for its cardinality.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile

open Module ThreePlane.Frame ThreePlane.Bridge ThreePlane.Pair ThreePlane.Cover ThreePlane.Place

variable {K ι : Type} [Field K] [CharZero K] [Fintype ι] {k n m : ℕ}
    {a : ι → Fin k → ℕ}

theorem centers_finite (s : Shape a n m) : (centers s).Finite :=
  (Set.finite_Iic k).subset fun _ ht => (centers_bounds s ht).2

theorem rank_bound (s : Shape a n m) : (centers s).ncard ≤ min k m / 2 + 1 := by
  let A := Finset.range (min k m / 2 + 1)
  have h : (centers s).ncard ≤ (A : Set ℕ).ncard := by
    apply Set.ncard_le_ncard_of_injOn (fun t => (k-t)/2) _ _ (Finset.finite_toSet _)
    · intro r hr
      obtain ⟨l,u⟩ := centers_bounds s hr
      apply Finset.mem_range.mpr
      omega
    · intro r hr t ht e
      change (k - r) / 2 = (k - t) / 2 at e
      have ur := (centers_bounds s hr).2
      have ut := (centers_bounds s ht).2
      rcases lt_trichotomy r t with l|l|l
      · have := centers_gap s hr ht l
        omega
      · exact l
      have := centers_gap s ht hr l
      omega
  simpa only [Set.ncard_coe_finset,A,Finset.card_range] using h

theorem twice_iff_rank (K : Type) [Field K] [CharZero K] (s : Shape a n m)
    (p : ∃ P, Solution (geometricCell K ι n) a m P) :
    Twice (geometricAction K n m a) ↔ (centers s).ncard ≤ 2 := by
  have : Finite ↥(centers s \ {k}) := (centers_finite s).sdiff
  rw [twice_iff_centers, ← Set.ncard_le_one_iff_subsingleton,
    Set.ncard_sdiff_singleton_of_mem ((top_mem_centers_iff K s).mpr p)]
  omega

abbrev Ordered (K : Type) [Field K] (n m : ℕ) (a : ι → Fin k → ℕ) :=
  ↥(solutions (geometricCell K ι n) a m) × ↥(solutions (geometricCell K ι n) a m)

/-- Simultaneous Galois conjugacy, including the diagonal. -/
def pairSetoid (K : Type) [Field K] [CharZero K] (s : Shape a n m) :
    Setoid (Ordered K n m a) where
  r x y := ∃ σ, geometricAction K n m a σ x.1 = y.1 ∧ geometricAction K n m a σ x.2 = y.2
  iseqv := by
    have e (x y : Ordered K n m a) := orbit_iff_center s x.1 x.2 y.1 y.2
    exact ⟨fun x => (e x x).mpr rfl,fun {x y} h => (e y x).mpr ((e x y).mp h).symm,
      fun {x y z} h k => (e x z).mpr (((e x y).mp h).trans ((e y z).mp k))⟩

def label (s : Shape a n m) (x : Ordered K n m a) : ↥(centers s) :=
  ⟨(profile x.1 x.2).1,(centers_iff K s _).mpr ⟨x.1,x.2,rfl⟩⟩

/-- One orbit per possible dimension, over every characteristic-zero
constant field. -/
def orbitEquiv (K : Type) [Field K] [CharZero K] (s : Shape a n m) :
    Quotient (pairSetoid K s) ≃ ↥(centers s) := by
  let f : Quotient (pairSetoid K s) → ↥(centers s) :=
    Quotient.lift (label s) (fun x y h => Subtype.ext ((orbit_iff_center s x.1 x.2 y.1 y.2).mp h))
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y fun u v h => Quotient.sound ?_
    exact (orbit_iff_center s u.1 u.2 v.1 v.2).mpr (congrArg Subtype.val h)
  rintro ⟨t,ht⟩
  obtain ⟨P,Q,rfl⟩ := (centers_iff K s t).mp ht
  exact ⟨Quotient.mk _ (P,Q),Subtype.ext rfl⟩

theorem orbit_count (K : Type) [Field K] [CharZero K] (s : Shape a n m) :
    Nat.card (Quotient (pairSetoid K s)) = (centers s).ncard :=
  Nat.card_congr (orbitEquiv K s)

end ThreePlane.Profile
