module

public import ThreeGlobal.ProfileMixed
public import ThreeGlobal.ProfileConsequences
public import ThreeGlobal.ProfileInteger

/-!
# The dimension of the common plane is a complete invariant

Place two ordered pairs over the same first solution. On the common
framed tuple the two self-pairings are nonpositive and both mixed
pairings are nonnegative. Subtracting gives a nonpositive Euler square.
The integral arm estimate then separates distinct profiles at the center.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Profile

open Module ThreePlane.Frame ThreePlane.Bridge ThreePlane.Pair ThreePlane.Cover ThreePlane.Place

variable {K ι : Type} [Field K] [CharZero K] [Fintype ι] {k n m : ℕ}
    {a : ι → Fin k → ℕ}

theorem expand_injective (s : Shape a n m) : Function.Injective (expandMarks s) := by
  rintro ⟨r,x⟩ ⟨t,y⟩ h
  refine Prod.ext (congrFun h none) ?_
  change x = y
  funext i j
  have he := congrFun h (some (i,mark s i j))
  simpa only [expandMarks,count_mark (mark_strict s i), Nat.add_one_ne_zero, ↓reduceDIte,
    Nat.add_sub_cancel, Fin.eta] using he

/-- Two profiles meet on the same left subrepresentation. This gives
the mixed estimate in both orders, including coincident planes. -/
theorem difference_bound (s : Shape a n m)
    (P Q U V : ↥(solutions (geometricCell K ι n) a m)) :
    let d := asInt (expandMarks s (profile P Q)) - asInt (expandMarks s (profile U V))
    euler d d ≤ 0 := by
  obtain ⟨σ,hσ⟩ := global_transitive_all s ⟨P.val,P.property⟩ U P
  obtain ⟨L,_,_,F,hc,hi,har,hl⟩ := common_frame K s
  let T := geometricAction K n m a σ V
  have h : profile U V = profile P T := by
    rw [← invariant σ U V,hσ]
  dsimp only
  rw [h, ← hc P Q, ← hc P T]
  exact gap_square _ _ (heights s) k
    (diagonal_bound s (F P Q) (hi P Q)) (diagonal_bound s (F P T) (hi P T))
    (mixed_bound (F P Q) (F P T) (hi P Q) (har P Q P T) (hl P Q T))
    (mixed_bound (F P T) (F P Q) (hi P T) (har P T P Q) (hl P T Q))

theorem profile_gap (s : Shape a n m)
    (P Q U V : ↥(solutions (geometricCell K ι n) a m))
    (lo : (profile P Q).1 ≤ (profile U V).1 + 1)
    (hi : (profile U V).1 ≤ (profile P Q).1 + 1) :
    profile P Q = profile U V := by
  let d := asInt (expandMarks s (profile P Q)) - asInt (expandMarks s (profile U V))
  have he : d none = ((profile P Q).1 : ℤ) - (profile U V).1 := rfl
  have hz : d = 0 := euler_gap d (difference_bound s P Q U V) (by omega) (by omega)
  apply expand_injective s
  funext v
  have h : (↑(expandMarks s (profile P Q) v) : ℤ) - ↑(expandMarks s (profile U V) v) = 0 :=
    congrFun hz v
  omega

/-- No intermediate flag steps occur in the orbit criterion. -/
theorem orbit_iff_center (s : Shape a n m)
    (P Q U V : ↥(solutions (geometricCell K ι n) a m)) :
    (∃ σ, geometricAction K n m a σ P = U ∧ geometricAction K n m a σ Q = V) ↔
      finrank (Generic K ι n) ↥(P.val ⊓ Q.val) = finrank (Generic K ι n) ↥(U.val ⊓ V.val) := by
  rw [orbit_iff s]
  change _ ↔ (profile P Q).1 = (profile U V).1
  exact ⟨fun h => congrArg Prod.fst h, fun h => profile_gap s P Q U V (by omega) (by omega)⟩

/-- There are no consecutive dimensions in the set recognized by
the integer minors. The diagonal is included. -/
theorem centers_gap (s : Shape a n m) {r t : ℕ} (hr : r ∈ centers s)
    (ht : t ∈ centers s) (hlt : r < t) : r + 2 ≤ t := by
  obtain ⟨P,Q,rfl⟩ := (centers_iff ℚ s r).mp hr
  obtain ⟨U,V,rfl⟩ := (centers_iff ℚ s t).mp ht
  by_contra! h
  exact hlt.ne (congrArg Prod.fst (profile_gap s P Q U V (by omega) (by omega)))

theorem centers_bounds (s : Shape a n m) {t : ℕ} (ht : t ∈ centers s) :
    k - m ≤ t ∧ t ≤ k := by
  obtain ⟨d,h,hc⟩ := ht
  have f := h.1 none
  change d none ≤ k ∧ k + (k - d none) ≤ n at f
  have := s.size
  omega

/-- In any rank and over any characteristic-zero constant field, transitivity
on distinct ordered pairs is a finite test on integer polynomials. -/
theorem twice_iff_centers (K : Type) [Field K] [CharZero K] (s : Shape a n m) :
    Twice (geometricAction K n m a) ↔ (centers s \ {k}).Subsingleton := by
  constructor
  · rintro h r ⟨hr,hne⟩ t ⟨ht,hne'⟩
    obtain ⟨P,Q,rfl⟩ := (centers_iff K s r).mp hr
    obtain ⟨U,V,rfl⟩ := (centers_iff K s t).mp ht
    exact (orbit_iff_center s P Q U V).mp (h P Q U V
      (fun hp => hne ((first_eq_iff P Q).mpr hp)) (fun hu => hne' ((first_eq_iff U V).mpr hu)))
  intro h P Q U V hp hu
  apply (orbit_iff_center s P Q U V).mpr
  exact h (x := (profile P Q).1) (y := (profile U V).1)
    ⟨(centers_iff K s _).mpr ⟨P,Q,rfl⟩,fun he => hp ((first_eq_iff P Q).mp he)⟩
    ⟨(centers_iff K s _).mpr ⟨U,V,rfl⟩,fun he => hu ((first_eq_iff U V).mp he)⟩

end ThreePlane.Profile
