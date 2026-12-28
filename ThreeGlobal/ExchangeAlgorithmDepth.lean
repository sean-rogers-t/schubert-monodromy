module

public import ThreeGlobal.ExchangeAlgorithmCompare

/-!
# Exact length of the packet reduction

Each nonterminal step removes one unit of subset size, including at a
balanced level. Thus the outer recursion can be bounded entirely by the
dimensions of the original rectangle. This is not a bound on the cost of
the inner polynomial decisions.
-/

@[expose] public section
namespace ThreePlane.Exchange.Algorithm

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Frame ThreePlane.Bridge
open ThreePlane.Cover ThreePlane.Duality Wreath

variable {K L ι : Type} [Field K] [Field L] [CharZero K] [IsAlgClosed K] [Algebra K L] [IsAlgClosed L]
  [Fintype ι] [Encodable ι] [DecidableEq ι] {n k m : ℕ}
  {r : VectorZ ι n} {ar : ι → Arrows n L}

theorem restore_length {xs : List (ℕ × ℕ)} {N j : ℕ} (lo : 1 ≤ j)
    (head : 2 ≤ j → xs.head? = some (N,j-1)) :
    offDiagonal (restore N j xs) = offDiagonal xs + 1 := by
  by_cases hj : j = 1
  · simp [restore, hj, offDiagonal, Nat.add_comm]
  obtain ⟨ys, rfl⟩ := List.head?_eq_some_iff.mp (head (by omega))
  simp only [offDiagonal,restore,ite_eq_right hj,List.tail_cons,List.map_cons,List.sum_cons]
  omega

/-- Count nonterminal calls, with an explicit recursion bound. -/
def stepsUsed : ℕ → VectorZ ι n → ℕ
  | 0, _ => 0
  | f+1, s => if degree s ≤ 1 then 0 else stepsUsed f (reduce s).1 + 1

theorem run_length (q : Problem K ar r) (pos : 0 < Nat.card (Fiber ar r))
    {xs : List (ℕ × ℕ)} (g : Tower (action K ar r) xs) (fuel : ℕ) :
    stepsUsed fuel r = min fuel (offDiagonal xs) ∧
    (offDiagonal xs ≤ fuel → run fuel r = xs) := by
  induction fuel generalizing r xs with
  | zero =>
    refine ⟨by simp [stepsUsed], fun h => ?_⟩
    cases xs with
    | nil => rfl
    | cons a t =>
      have l := (g.parameters a List.mem_cons_self).1
      simp only [offDiagonal,List.map_cons,List.sum_cons] at h
      omega
  | succ fuel ih =>
    rw [stepsUsed, run, degree_eq q]
    by_cases le : Nat.card (Fiber ar r) ≤ 1
    · obtain ⟨small,⟨X⟩⟩ := Nat.card_eq_one_iff_unique.mp
        (show Nat.card (Fiber ar r) = 1 by omega)
      have e := g.unique (.point ⟨X,fun _ => small.elim _ _⟩)
      subst xs
      simp [le,offDiagonal]
    have : Nontrivial (Fiber ar r) := by
      rcases subsingleton_or_nontrivial (Fiber ar r) with s|t
      · exact (le (Nat.card_eq_one_iff_unique.mpr
          ⟨s,(Nat.card_pos_iff.mp pos).1⟩).le).elim
      exact t
    obtain ⟨p,more,_,lo,_,_,_,lift⟩ := reduce_step q
    let ys := (classify (reduce r).1).2
    have old : Tower (action K ar (reduce r).1) ys := (classify_packet p).2
      (more.trans_eq (classify_packet p).1.symm)
    obtain ⟨hd,t⟩ := lift _ old
    obtain ⟨e,rn⟩ := ih p more old
    rw [ite_eq_right le, ite_eq_right le, g.unique t,restore_length lo hd,e]
    exact ⟨by omega,fun h => congrArg (restore _ _) (rn (by omega))⟩

/-- Upper bound determined before any degree calculation. -/
def depth (k m labels : ℕ) : ℕ := min k m / (if labels ≤ 3 then 3 else 2)

variable {a : ι → Fin k → ℕ}

theorem shape_length (s : Shape a n m) {xs : List (ℕ × ℕ)}
    (h : tower s = some xs) :
    let fuel := depth k m (Fintype.card ι)
    let u := ranks (heights s) k
    offDiagonal xs ≤ fuel ∧ stepsUsed fuel u = offDiagonal xs ∧ run fuel u = xs := by
  have g := (tower_geometric (AlgebraicClosure ℚ) s xs).mp h
  obtain ⟨two,three⟩ := g.profile_bound s
  have bd : offDiagonal xs ≤ depth k m (Fintype.card ι) := by
    unfold depth
    split
    next f => have := three f; omega
    · omega
  obtain ⟨L,_,_,_,ar,hi,⟨u⟩⟩ := packet_bridge (AlgebraicClosure ℚ) s
  have q : Problem (AlgebraicClosure ℚ) ar (ranks (heights s) k) := ⟨hi,euler_shape s⟩
  have t := g.transfer u.same
  have pos := Nat.card_pos_iff.mpr ⟨t.full.nonempty,q.finite⟩
  obtain ⟨eq,rn⟩ := run_length q pos t (depth k m (Fintype.card ι))
  exact ⟨bd,eq.trans (min_eq_right bd),rn bd⟩

/-- Return the tower with dimension-only fuel. -/
def bounded (s : Shape a n m) : Option (List (ℕ × ℕ)) :=
  let u := ranks (heights s) k
  if degree u = 0 then none else some (run (depth k m (Fintype.card ι)) u)

theorem bounded_eq (s : Shape a n m) : bounded s = ThreePlane.Compute.compute s := by
  rw [← (agree s).2]
  cases h : tower s with
  | none =>
    have hz : degree (ranks (heights s) k) = 0 :=
      (packet_degree ℚ s).trans ((tower_none ℚ s).mp h)
    simp [bounded,hz]
  | some xs =>
    have hz : degree (ranks (heights s) k) ≠ 0 :=
      fun z => by simp [tower,show (fromShape s).1 = 0 from z] at h
    simp only [bounded,ite_eq_right hz,(shape_length s h).2.2]

end ThreePlane.Exchange.Algorithm
