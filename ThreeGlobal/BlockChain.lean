module

public import ThreeGlobal.BlockPrimitive
public import ThreeGlobal.ProfileFew

/-!
# The first obstruction to comparable invariant partitions

Incomparable invariant equivalences produce an ordered triple with
three distinct off-diagonal dimensions, one of them outside both sets.
This forces at least four orbits on ordered pairs including the diagonal.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Blocks

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Pair ThreePlane.Cover ThreePlane.Place
open Module ThreePlane.Profile

variable {K ι I J : Type} [Field K] {n k m : ℕ} {a : ι → Fin k → ℕ}

variable [Fintype ι] {T U : Set ℕ}

theorem outside (K : Type) [Field K] [CharZero K] (s : Shape a n m)
    (ht : Admissible s T) (hu : Admissible s U) {t u : ℕ}
    (te : t ∈ T) (tu : t ∉ U) (ue : u ∈ U) (ut : u ∉ T) :
    ∃ H P R : Points K ι n m a, (profile H P).1 = t ∧ (profile H R).1 = u ∧
      (profile P R).1 ∉ T ∪ U := by
  obtain ⟨H,P,rfl⟩ := (centers_iff K s _).mp (ht.1 te)
  obtain ⟨V,W,rfl⟩ := (centers_iff K s _).mp (hu.1 ue)
  have hh : (profile V V).1 = (profile H H).1 :=
    ((first_eq_iff V V).mpr rfl).trans ((first_eq_iff H H).mpr rfl).symm
  obtain ⟨σ,hσ,_⟩ := (orbit_iff_center s V V H H).mpr hh
  let R := geometricAction K n m a σ W
  have he : (profile H R).1 = (profile V W).1 := by
    rw [← hσ]
    exact congrArg Prod.fst (invariant σ V W)
  refine ⟨H,P,R,rfl,he,?_⟩
  rintro (h|h)
  · apply ut
    rw [← he]
    exact (triple_test K s ht.1 ht.2.1).mp ht H P R te h
  apply tu
  have hs : (profile R P).1 = (profile P R).1 := by
    change finrank (Generic K ι n) ↥(R.val ⊓ P.val) = finrank _ ↥(P.val ⊓ R.val)
    rw [inf_comm]
  exact (triple_test K s hu.1 hu.2.1).mp hu H R P (he.symm ▸ ue) (hs.symm ▸ h)

theorem rank_of_incomparable (s : Shape a n m) (ht : Admissible s T) (hu : Admissible s U)
    (h : ¬ T ⊆ U) (g : ¬ U ⊆ T) : 4 ≤ (centers s).ncard := by
  obtain ⟨t,te,tu⟩ := Set.not_subset.mp h
  obtain ⟨u,ue,ut⟩ := Set.not_subset.mp g
  obtain ⟨H,P,R,_,_,hz⟩ := outside ℚ s ht hu te tu ue ut
  let z := (profile P R).1
  have hc : z ∈ centers s := (centers_iff ℚ s z).mpr ⟨P,R,rfl⟩
  have hu' : u ≠ k := fun e => ut (e.symm ▸ ht.2.1)
  have ht' : t ∉ ({u,k} : Set ℕ) := by
    rintro (rfl|rfl)
    · exact ut te
    · exact tu hu.2.1
  have hz' : z ∉ ({t,u,k} : Set ℕ) := by
    rintro (he|he|he)
    · exact hz (.inl (show z ∈ T from he.symm ▸ te))
    · exact hz (.inr (show z ∈ U from he.symm ▸ ue))
    exact hz (.inl (show z ∈ T from he.symm ▸ ht.2.1))
  have hs : ({z,t,u,k} : Set ℕ) ⊆ centers s := by
    rintro v (rfl|rfl|rfl|rfl)
    · exact hc
    · exact ht.1 te
    · exact hu.1 ue
    exact ht.1 ht.2.1
  have hn := Set.ncard_le_ncard hs (centers_finite s)
  rw [Set.ncard_insert_of_notMem hz',Set.ncard_insert_of_notMem ht',
    Set.ncard_insert_of_notMem (show u ∉ ({k} : Set ℕ) from hu'),
    Set.ncard_singleton] at hn
  exact hn

theorem invariant_chain [CharZero K] (s : Shape a n m)
    (p : ∃ P, Solution (geometricCell K ι n) a m P)
    (h : (centers s).ncard ≤ 3)
    (B C : Setoid (Points K ι n m a)) (b : Invariant B) (c : Invariant C) :
    B ≤ C ∨ C ≤ B := by
  let e := blockOrder s p
  have ht := encoded_admissible s p b
  have hu := encoded_admissible s p c
  by_contra! bad
  have x : ¬ encoded B ⊆ encoded C := fun he =>
    bad.1 ((e.map_rel_iff' (a := ⟨B,b⟩) (b := ⟨C,c⟩)).mp he)
  have y : ¬ encoded C ⊆ encoded B := fun he =>
    bad.2 ((e.map_rel_iff' (a := ⟨C,c⟩) (b := ⟨B,b⟩)).mp he)
  have := rank_of_incomparable s ht hu x y
  omega

theorem small_chain [CharZero K] (s : Shape a n m)
    (p : ∃ P, Solution (geometricCell K ι n) a m P)
    (small : min k m ≤ 5 ∨ Fintype.card ι ≤ 3 ∧ min k m ≤ 8)
    (B C : Setoid (Points K ι n m a)) (b : Invariant B) (c : Invariant C) :
    B ≤ C ∨ C ≤ B := by
  refine invariant_chain s p ?_ B C b c
  rcases small with h|⟨h,t⟩
  · have := rank_bound s
    omega
  have := rank_bound_three s h
  omega

end ThreePlane.Blocks
