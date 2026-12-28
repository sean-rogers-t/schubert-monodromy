module

public import ThreeGlobal.ExchangeLocalGeometry
public import ThreeGlobal.ExchangeCanonicalFlags
public import ThreeGlobal.ProfileCentral

/-!
# Pair distances at minimum height

Each step in a row of the ordered pair table costs at least two dimensions.
The steps before and after a specified entry bound its distance from both
sides. At minimum height these bounds coincide.
-/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge ThreePlane.Pair ThreePlane.Place

variable {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ} {xs : List (ℕ × ℕ)}
    {z : ↥(solutions (geometricCell K ι n) a m) → ↥(solutions (geometricCell K ι n) a m) → ℕ}

/-- Both sides of the Grassmannian rectangle bound the total distance. -/
theorem delta_bounds (s : Shape a n m) (num : Numbering (geometricAction K n m a) xs z)
    (o : OrderData delta z k (offDiagonal xs)) (P Q) :
    2 * z P Q ≤ delta P Q ∧
      delta P Q + 2 * (offDiagonal xs - z P Q) ≤ min k m := by
  have mem (R) : (profile P R).1 ∈ centers s := (centers_iff K s _).mpr ⟨P,R,rfl⟩
  have step (U V) (lt : z P U < z P V) : delta P U + 2 ≤ delta P V := by
    have h := (o.same P U P V).mpr lt
    have := (centers_bounds s (mem U)).2
    unfold delta at h ⊢
    have := centers_gap s (mem V) (mem U) (by omega)
    omega
  have span (U V) (le : z P U ≤ z P V) :
      delta P U + 2 * z P V ≤ delta P V + 2 * z P U := by
    suffices ∀ i, z P U ≤ i → ∀ R, z P R = i →
        delta P U + 2 * i ≤ delta P R + 2 * z P U from this _ le V rfl
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      intro R hR
      have := o.same P R P U
      omega
    | succ i _ ih =>
      intro R hR
      obtain ⟨T,hT⟩ := num.present P i (by have := num.bound P R; omega)
      have := ih T hT
      have := step T R (by omega)
      omega
  constructor
  · have := span P Q (by rw [(num.zero P P).mpr rfl]; exact Nat.zero_le _)
    have := (num.zero P P).mpr rfl
    omega
  obtain ⟨V,hV⟩ := num.present P (offDiagonal xs) le_rfl
  have above := span Q V (by rw [hV]; exact num.bound P Q)
  have := num.bound P Q
  have := (centers_bounds s (mem V)).1
  unfold delta at above ⊢
  omega

theorem tight_delta (s : Shape a n m) (num : Numbering (geometricAction K n m a) xs z)
    (o : OrderData delta z k (offDiagonal xs)) (tight : k = 2 * offDiagonal xs) :
    ∀ P Q, delta P Q = 2 * z P Q := by
  intro P Q
  obtain ⟨lo,hi⟩ := delta_bounds s num o P Q
  omega

omit [CharZero K] [Fintype ι] in
private theorem flag_delta (P Q : ↥(solutions (geometricCell K ι n) a m)) :
    rankDistance flagPlane k P Q = (delta P Q : ℤ) :=
  (Nat.cast_sub ((Submodule.finrank_mono
    (show P.val ⊓ Q.val ≤ P.val from inf_le_left)).trans_eq P.property.1)).symm

theorem tight_flags (s : Shape a n m)
    (num : OrderedNumbers (geometricAction K n m a) xs (rankDistance flagPlane k) z)
    (tight : k = 2 * offDiagonal xs) :
    ∀ P Q, rankDistance flagPlane k P Q = 2 * (z P Q : ℤ) := by
  have o : OrderData delta z k (offDiagonal xs) := by
    refine ⟨?_,fun _ _ => pair_distance_zero _ _,fun _ _ => Nat.sub_le _ _,?_⟩
    · intro P Q U V
      have h := num.2 P Q U V
      rwa [flag_delta,flag_delta,Nat.cast_lt] at h
    intro i hi
    obtain ⟨P⟩ := num.1.tower.full.nonempty
    exact ⟨P,num.1.present P (i+1) hi⟩
  intro P Q
  rw [flag_delta,tight_delta s num.1 o tight P Q,Nat.cast_mul,Nat.cast_ofNat]

theorem tight_incidence (s : Shape a n m)
    {w : GeoPoints (schubertMap K n m a) (AlgebraicClosure (CellField K ι n)) →
      GeoPoints (schubertMap K n m a) (AlgebraicClosure (CellField K ι n)) → ℕ}
    (num : OrderedNumbers (incidenceAction K n m a) xs (rankDistance incidentPlane k) w)
    (tight : k = 2 * offDiagonal xs) :
    ∀ X Y, rankDistance incidentPlane k X Y = 2 * (w X Y : ℤ) := by
  let e := fieldLifts (generic_rows K n m a) s.size
  have act : SameAction (incidenceAction K n m a) (geometricAction K n m a) e :=
    SameAction.of_equivariant (incidence_equivariant K a s.size)
  have eq (X Y) : rankDistance flagPlane k (e X) (e Y) = rankDistance incidentPlane k X Y := by
    have plane (T) : (e T).val = incidentPlane T := fieldLifts_apply _ _ _
    rw [rankDistance,rankDistance,flagPlane,flagPlane,plane X,plane Y]
  have ord : OrderedNumbers (geometricAction K n m a) xs (rankDistance flagPlane k) _ :=
    num.transport act fun P Q => by rw [← eq,e.apply_symm_apply,e.apply_symm_apply]
  intro X Y
  rw [← eq]
  simpa only [e.symm_apply_apply] using tight_flags s ord tight (e X) (e Y)

end ThreePlane.Exchange.Wreath.Local
