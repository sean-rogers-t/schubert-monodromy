module

public import ThreeGlobal.ExchangeComplexityCoverCost
public import ThreeGlobal.ExchangeComplexityScreen

/-!
# Optional certificates on raw input lists

No proof of the proposed row choices or prices is required. Failure
just leaves the partition solver in charge. The time for supplying
or searching for extra certificates is separate from the charge of
the two default routes.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Separation

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality ThreePlane.Bridge
open ThreePlane.Exchange.Wreath ThreePlane.Place

variable {ι K : Type} {k m n a d : ℕ} {p : ι → Fin k → ℕ}
    {z : VectorZ ι n}

variable [Fintype ι] [DecidableEq ι] [Encodable ι]
variable [Field K] [CharZero K]

theorem level_windows (prices : Prices) (cuts : List (ι → Fin k)) (s : Shape p n m)
    (ok : windows prices cuts p m (Fintype.card ι) ≤ 1)
    (many : 1 < genericDegree K n m p) :
    Tower (geometricAction K n m p) [(genericDegree K n m p,1)] ∧
    Tower (incidenceAction K n m p) [(genericDegree K n m p,1)] := by
  have m1 : 1 < (fromShape s).1 := by rwa [packet_degree K s]
  let xs := (fromShape s).2
  obtain ⟨g,i,_⟩ := fromShape_spec K s (Nat.zero_lt_of_lt m1)
  have b : offDiagonal xs ≤ 1 := by
    let C := AlgebraicClosure ℚ
    obtain ⟨L,_,_,_,ar,hi,_⟩ := packet_bridge C s
    let r := ranks (heights s) k
    have q : Problem C ar r := ⟨hi,euler_shape s⟩
    have t := (classify_packet q).2 (show 0 < (fromShape s).1 by omega)
    exact le_trans (orbit_cover (prices := prices) (cuts := cuts)
      s q t (greedy_cover _ _ (gap_pos _))) ok
  have gs : Tower (geometricAction K n m p) xs := g
  have incs : Tower (incidenceAction K n m p) xs := i
  have d : genericDegree K n m p = towerDegree xs := gs.degree
  have params := gs.parameters
  match xs with
  | [] =>
    have one : genericDegree K n m p = 1 := d
    omega
  | [(x,y)] =>
    have lo : 1 ≤ y := (params (x,y) (by simp)).1
    simp only [offDiagonal,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero] at b
    have e : y = 1 := by omega
    subst y
    have hd : genericDegree K n m p = x := by
      simpa only [towerDegree,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
        Nat.choose_one_right,mul_one] using d
    rw [hd]
    exact ⟨gs,incs⟩
  | x :: y :: ys =>
    have lo := (params x (by simp)).1
    have hi := (params y (by simp)).1
    simp only [offDiagonal,List.map_cons,List.sum_cons] at b
    omega

theorem compute_windows (K : Type) [Field K] [CharZero K] (s : Shape p n m)
    (prices : Prices) (cuts : List (ι → Fin k))
    (ok : windows prices cuts p m (Fintype.card ι) ≤ 1) : answer (compute s) = Pieri.single (genericDegree K n m p) := by
  unfold Pieri.single
  split
  next zero => rw [(compute_eq_none K s).mpr zero]; rfl
  next pos =>
    split
    next one => rw [(compute_eq_nil K s).mpr one]; rfl
    next many =>
      rw [(compute_eq_some K s _).mpr (level_windows prices cuts s ok (show 1 < genericDegree K n m p by omega))]
      simp [answer]


def assisted (k m : ℕ) (l : List (List ℕ)) (prices : Prices)
    (cuts : List (Fin l.length → Fin k)) : Answer :=
  match h : validate k m l with
  | some e => .invalid e
  | none =>
    if 3 ≤ k ∧ k ≤ m ∧ windows prices cuts (Compute.rows k l) m l.length ≤ 1 then
      let s := ((validate_eq_none_iff ..).mp h).2
      Pieri.single (Score.Dyadic.degree (Product.ofShape s (Equiv.refl _)))
    else Complexity.Screen.solve k m l

theorem assisted_eq (k m : ℕ) (l : List (List ℕ)) (prices : Prices)
    (cuts : List (Fin l.length → Fin k)) :
    assisted k m l prices cuts = Compute.classify k m l := by
  rw [assisted]
  split
  next err e => unfold Compute.classify; split <;> grind
  next h =>
    split
    next ok =>
      let s := ((validate_eq_none_iff ..).mp h).2
      have gate : windows prices cuts (Compute.rows k l) m (Fintype.card (Fin l.length)) ≤ 1 := by
        rw [Fintype.card_fin]
        exact ok.2.2
      rw [classify_valid ((validate_iff_validInput ..).mp h),compute_windows ℚ s prices cuts gate,
        Product.generic_degree ℚ s (Equiv.refl _)]
      apply congrArg Pieri.single
      exact (Score.Dyadic.degree_eq _).trans (Product.Hybrid.degree_eq _)
    exact Complexity.Screen.solve_eq ..

end ThreePlane.Compute.LR.Separation
