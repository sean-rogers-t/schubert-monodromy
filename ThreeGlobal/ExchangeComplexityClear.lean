module

public import ThreeGlobal.ExchangeComplexitySaving

/-! A decision procedure for symmetry from the rows of the input alone. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Separation

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality ThreePlane.Bridge
open ThreePlane.Exchange.Wreath ThreePlane.Place

variable {ι K : Type} {k m n a d : ℕ} {p : ι → Fin k → ℕ}
    {z : VectorZ ι n}

variable [Fintype ι]

def Reject (p : ι → Fin k → ℕ) (m a : ℕ) : Prop := saving p a < a * (m+a-k)

instance (p : ι → Fin k → ℕ) (m a : ℕ) : Decidable (Reject p m a) := by
  unfold Reject
  infer_instance

/-- Each possible distance is tested separately. -/
def clear (p : ι → Fin k → ℕ) (m d : ℕ) : Bool :=
  decide (∀ u : Fin k, Fast.orbitGap d ≤ u.val →
    u.val + Fast.orbitGap d ≤ k → Saving.Reject p m u.val)

private theorem valid {v : VectorZ ι n} {e : Fin d ≃ ι}
    (h : Inside.fitsWith e v z = true) : Inside.Valid v z := by
  rw [Inside.fitsWith] at h
  split at h
  · assumption
  contradiction

theorem possible (s : Shape p n m) {e : Fin d ≃ ι}
    (hit : (DP.meetings (ranks (heights s) k)).Feasible e z)
    (cen : z none = a) : ¬Reject p m a := by
  let r := ranks (heights s) k
  change euler z (dims ι n - (r+r-z)) = 0 ∧
    Inside.fitsWith e r z = true ∧ Inside.fitsWith e (dims ι n-r) (r-z) = true at hit
  have b := (euler_saving s (valid hit.2.1) (valid hit.2.2).2 cen).trans_eq hit.1
  unfold Reject
  by_cases large : k ≤ m+a
  · have eq : (m : ℤ) - k + a = ↑(m+a-k) := by omega
    rw [eq] at b
    exact not_lt_of_ge (by exact_mod_cast (sub_nonpos.mp b))
  rw [Nat.sub_eq_zero_of_le (by omega),mul_zero]
  exact Nat.not_lt_zero _

variable [Encodable ι] [DecidableEq ι]

/-- An upper bound on all surviving centers bounds the whole tower. -/
theorem survivors (s : Shape p n m) (many : 1 < (fromShape s).1) :
    ∃ a : ℕ, Fast.orbitGap (Fintype.card ι) * (offDiagonal (fromShape s).2 - 1) ≤ a ∧
      a + Fast.orbitGap (Fintype.card ι) ≤ k ∧ ¬Saving.Reject p m a := by
  let C := AlgebraicClosure ℚ
  obtain ⟨L,_,_,_,ar,hi,_⟩ := packet_bridge C s
  let r := ranks (heights s) k
  have q : Problem C ar r := ⟨hi,euler_shape s⟩
  have t := (classify_packet q).2 (show 0 < (fromShape s).1 by omega)
  have d : 1 < Nat.card (Fiber ar r) := many.trans_eq (degree_eq q)
  have : Nontrivial (Fiber ar r) := by
    rcases subsingleton_or_nontrivial (Fiber ar r) with e|e
    · exact (d.not_ge (Nat.card_eq_one_iff_unique.mpr ⟨e,t.full.nonempty⟩).le).elim
    exact e
  obtain ⟨b,h⟩ := q.minimum
  obtain ⟨A,B,ed⟩ := h.attains
  have center : rk (A.val ⊓ B.val) none = r none - b none := by rw [ed.ranks.1]; rfl
  have o : DP.Ordinary r :=
      ⟨Pure.complex_copy q A,Inside.increasing s,Inside.increasing_complement s⟩
  let e := (Fintype.equivFin ι).symm
  have hit := (o.meet e (rk (A.val ⊓ B.val))).mpr
      ((Joint.pair_iff q.free _ _ _).mpr ⟨A,B,rfl⟩)
  have c := Fast.Radius.nearest_gap q h
  have res := Fast.Radius.nearest_reserve q h t
  have a : r none = k := rfl
  have pos : 0 ≤ rk (A.val ⊓ B.val) none := rk_nonneg _ _
  rw [a] at center res
  rw [center] at pos
  refine ⟨_,res,by omega,Saving.possible s hit ?_⟩
  rw [center,Int.toNat_of_nonneg pos]

variable {K : Type} [Field K] [CharZero K]

theorem level (s : Shape p n m) (ok : clear p m (Fintype.card ι) = true)
    (many : 1 < genericDegree K n m p) :
    Tower (geometricAction K n m p) [(genericDegree K n m p,1)] ∧
    Tower (incidenceAction K n m p) [(genericDegree K n m p,1)] := by
  have m1 : 1 < (fromShape s).1 := by rwa [packet_degree K s]
  let xs := (fromShape s).2
  obtain ⟨g,i,_⟩ := fromShape_spec K s (Nat.zero_lt_of_lt m1)
  have b : offDiagonal xs ≤ 1 := by
    obtain ⟨a,lo,hi,no⟩ := survivors s m1
    by_contra! ht
    have low : Fast.orbitGap (Fintype.card ι) ≤ a :=
      (Nat.le_mul_of_pos_right _ (show 0 < offDiagonal xs - 1 by omega)).trans lo
    have pos : 0 < Fast.orbitGap (Fintype.card ι) := by unfold Fast.orbitGap; split <;> decide
    exact no (of_decide_eq_true ok ⟨a,by omega⟩ low hi)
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

theorem compute_clear (K : Type) [Field K] [CharZero K] (s : Shape p n m)
    (ok : clear p m (Fintype.card ι) = true) : answer (compute s) = Pieri.single (genericDegree K n m p) := by
  unfold Pieri.single
  split
  next zero => rw [(compute_eq_none K s).mpr zero]; rfl
  next pos =>
    split
    next one => rw [(compute_eq_nil K s).mpr one]; rfl
    next many =>
      rw [(compute_eq_some K s _).mpr (level s ok (show 1 < genericDegree K n m p by omega))]
      simp [answer]


end ThreePlane.Compute.LR.Separation
