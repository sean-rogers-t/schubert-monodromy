module

public import ThreeGlobal.ExchangePieri

/-!
# One ordinary count suffices in small rank

The profile gap already proved in the classification forces the
entire canonical tower to be a singleton in nontrivial degree if
min(k,m) ≤ 3. With at most three flags it does so for min(k,m) ≤ 5.
No transitivity test or off-diagonal count is required.
-/

@[expose] public section
namespace ThreePlane.Compute.Pieri

open ThreePlane.Frame ThreePlane.Exchange.Wreath ThreePlane.Duality ThreePlane.Bridge
open ThreePlane.Place

def low (k m r : ℕ) : Prop := min k m ≤ 3 ∨ (r ≤ 3 ∧ min k m ≤ 5)

def single (d : ℕ) : Answer :=
  if d = 0 then .zero else if d = 1 then .positive 1 [] else .positive d [(d,1)]

variable {K ι : Type} [Field K] [CharZero K] [Fintype ι]
  {k n m : ℕ} {a : ι → Fin k → ℕ}

theorem level (s : Shape a n m) (h : low k m (Fintype.card ι))
    (many : 1 < genericDegree K n m a) :
    Tower (geometricAction K n m a) [(genericDegree K n m a,1)] ∧
    Tower (incidenceAction K n m a) [(genericDegree K n m a,1)] := by
  obtain ⟨xs,g,i,_⟩ := arithmetic_of_shape s (Nat.zero_lt_of_lt many)
  have b : offDiagonal xs ≤ 1 := by
    obtain ⟨two,three⟩ := g.profile_bound s
    rcases h with small|⟨few,five⟩
    · omega
    have := three few
    omega
  have d : genericDegree K n m a = towerDegree xs := g.degree
  have params := g.parameters
  match xs with
  | [] =>
    have one : genericDegree K n m a = 1 := d
    omega
  | [(x,y)] =>
    have lo : 1 ≤ y := (params (x,y) (by simp)).1
    simp only [offDiagonal,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero] at b
    have e : y = 1 := by omega
    subst y
    have hd : genericDegree K n m a = x := by
      simpa only [towerDegree,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
        Nat.choose_one_right,mul_one] using d
    rw [hd]
    exact ⟨g,i⟩
  | x :: y :: ys =>
    have lo := (params x (by simp)).1
    have hi := (params y (by simp)).1
    simp only [offDiagonal,List.map_cons,List.sum_cons] at b
    omega

theorem compute_low [Encodable ι] (K : Type) [Field K] [CharZero K] (s : Shape a n m)
    (h : low k m (Fintype.card ι)) : answer (compute s) = single (genericDegree K n m a) := by
  unfold single
  split
  next zero => rw [(compute_eq_none K s).mpr zero]; rfl
  next pos =>
    split
    next one => rw [(compute_eq_nil K s).mpr one]; rfl
    next many =>
      rw [(compute_eq_some K s _).mpr (level s h (show 1 < genericDegree K n m a by omega))]
      simp [answer]

theorem classify_low (K : Type) [Field K] [CharZero K]
    {l : List (List ℕ)} (v : ValidInput k m l) (h : low k m l.length) :
    classify k m l = single (genericDegree K (k+m) m (rows k l)) := by
  rw [classify_valid v]
  exact compute_low K _ (by rwa [Fintype.card_fin])

end ThreePlane.Compute.Pieri
