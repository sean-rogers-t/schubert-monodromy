module

public import ThreeGlobal.ExchangeAlgorithmProjection
public import ThreeGlobal.ExchangeAlgorithmStep
public import ThreeGlobal.ExchangeSolve
public import Mathlib.Data.List.MinMax

/-!
# Rank searches on a fixed full star

Search for the greatest common subpacket of a nearest pair, then for the
two extremal ranks. A candidate need not be the whole intersection. Maximize
the center first, then all vertices, to remove this ambiguity. For the two
cuts move the larger or smaller witness to a prescribed solution by
transitivity. There is no need to test a generic quotient representation.
-/

@[expose] public section
namespace ThreePlane.Exchange.Algorithm

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Compute
open Projection

variable {K L ι : Type} [Field K] [Field L] [Algebra K L]
  {n : ℕ} {r b : VectorZ ι n} {ar : ι → Arrows n L}

variable [Fintype ι] [Encodable ι] [DecidableEq ι]

/-- Exhaustive candidates. Every coordinate is between zero and the
ambient dimension. -/
def candidates (ι : Type) [Fintype ι] [Encodable ι] [DecidableEq ι] (n : ℕ) :
    List (VectorZ ι n) :=
  (enum (ArmVertex ι n → Fin (n+1))).map fun f v => ((f v).val : ℤ)

theorem mem_candidates (X : Packet ι n L) : rk X ∈ candidates ι n := by
  have h : rk X ≤ dims ι n := (rk_mono (show X ≤ ⊤ from le_top)).trans_eq rk_top
  have hi (v : ArmVertex ι n) : (rk X v).toNat < n+1 := by
    have h' : rk X v ≤ (armDim v : ℤ) := h v
    have d : armDim v ≤ n := by
      rcases v with _|⟨i,j⟩
      · exact le_rfl
      exact Nat.le_of_lt_succ j.isLt
    omega
  exact List.mem_map.mpr ⟨fun v => ⟨_,hi v⟩,mem_enum _,funext fun v =>
    Int.toNat_of_nonneg (rk_nonneg X v)⟩

/-- The default rank is never used for an inhabited test. -/
def best {S : Type} [LinearOrder S] (accept : VectorZ ι n → Bool) (score : VectorZ ι n → S) :
    VectorZ ι n := (((candidates ι n).filter accept).argmax score).getD 0

private theorem best_eq {S : Type} [LinearOrder S] (accept : VectorZ ι n → Bool)
    (score : VectorZ ι n → S) (X : Packet ι n L) (hx : accept (rk X) = true)
    (ex : ∀ z, accept z = true → score (rk X) ≤ score z → z = rk X) :
    best accept score = rk X := by
  have mem : rk X ∈ (candidates ι n).filter accept :=
    List.mem_filter.mpr ⟨mem_candidates X,hx⟩
  unfold best
  cases eq : ((candidates ι n).filter accept).argmax score with
  | none =>
    rw [List.argmax_eq_none.mp eq] at mem
    contradiction
  | some z =>
    have hz : z ∈ ((candidates ι n).filter accept).argmax score := by rw [eq]; rfl
    exact ex z (List.mem_filter.mp (List.argmax_mem hz)).2 (List.le_of_mem_argmax mem hz)

def mass (r : VectorZ ι n) : ℤ := ∑ v, r v

def priority (r : VectorZ ι n) : ℤ ×ₗ ℤ := toLex (r none,mass r)

omit [Encodable ι] [DecidableEq ι] in
private theorem eq_of_mass {r z : VectorZ ι n} (le : z ≤ r) (h : mass r ≤ mass z) :
    z = r := by
  by_contra ne
  obtain ⟨v,hv⟩ := Function.ne_iff.mp ne
  exact (not_lt_of_ge h) (Finset.sum_lt_sum (fun i _ => le i)
    ⟨v,Finset.mem_univ _,lt_of_le_of_ne (le v) hv⟩)

def meetRank (r : VectorZ ι n) : VectorZ ι n :=
  best (fun z => (common r z).solve) priority

def lowerRank (r c : VectorZ ι n) : VectorZ ι n :=
  best (fun z => decide (euler z c = 0) && (nested z r).solve) mass

def upperRank (r w : VectorZ ι n) : VectorZ ι n :=
  best (fun z => decide (euler w (dims ι n - z) = 0) && (nested r z).solve) (fun z => -mass z)

variable [CharZero K] [IsAlgClosed L]

omit [Encodable ι] [DecidableEq ι] [IsAlgClosed L] in
theorem parameters (q : Problem K ar r) : AlgebraicIndependent ℤ (entries ar) :=
  q.free.restrictScalars (FaithfulSMul.algebraMap_injective ℤ K)

theorem nearest (q : Problem K ar r) (m : Minimum ar r b)
    {X Y : Fiber ar r} (e : Edge b X Y) :
    meetRank r = rk (X.val ⊓ Y.val) := by
  let := charZero_of_injective_algebraMap (algebraMap K L).injective
  have ok (z : VectorZ ι n) := (QF.solve_iff (common r z) _ (parameters q)).trans
    (common_iff ar r z)
  refine best_eq _ priority _ ((ok _).mpr ⟨X,Y,m.ne e,
    ⟨_,X.property.1.inf Y.property.1,rfl⟩,le_rfl⟩) ?_
  intro z hz h
  obtain ⟨Z,W,ne,A,le⟩ := (ok z).mp hz
  have h₀ : rk (X.val ⊓ Y.val) none ≤ z none ∧
      (rk (X.val ⊓ Y.val) none = z none → mass (rk (X.val ⊓ Y.val)) ≤ mass z) :=
    Prod.Lex.le_iff'.mp h
  have ht := m.least Z W ne
  have hA : z ≤ rk (Z.val ⊓ W.val) := A.property.2.symm.le.trans (rk_mono le)
  have hZ : z none ≤ rk (Z.val ⊓ W.val) none := hA none
  have hX := congrFun e.ranks.1 none
  rw [shift,Z.property.2,Pi.sub_apply] at ht
  rw [Pi.sub_apply] at hX
  have ed : Edge b Z W := m.center q (by rw [shift,Z.property.2,Pi.sub_apply]; omega)
  rw [ed.ranks.1,← e.ranks.1] at hA
  exact eq_of_mass hA (h₀.2 (by omega))

theorem greatest (q : Problem K ar r)
    {X : Fiber ar r} {U : Packet ι n L} {c : VectorZ ι n} (h : Lower ar X.val c U) :
    lowerRank r c = rk U := by
  let := charZero_of_injective_algebraMap (algebraMap K L).injective
  have ok (z : VectorZ ι n) := (QF.solve_iff (nested z r) _ (parameters q)).trans
    (nested_iff ar z r)
  unfold lowerRank
  refine best_eq _ mass U (Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.zero,
    (ok _).mpr ⟨⟨U,h.keep,rfl⟩,X,h.le⟩⟩) ?_
  intro a ha hm
  obtain ⟨z,ha⟩ := Bool.and_eq_true_iff.mp ha
  obtain ⟨A,Z,l⟩ := (ok a).mp ha
  obtain ⟨g,hg⟩ := q.orbit Z X
  have k : move g A.val ≤ X.val := by
    rw [← hg,action_val]
    exact (move g).monotone l
  have le := h.greatest _ (keep_move g A.property.1) k (by
    rw [rk_move,A.property.2]; exact of_decide_eq_true z)
  apply eq_of_mass _ hm
  simpa only [rk_move,A.property.2] using rk_mono le

theorem least (q : Problem K ar r)
    {X : Fiber ar r} {R : Packet ι n L} {w : VectorZ ι n} (h : Upper ar X.val w R) :
    upperRank r w = rk R := by
  let := charZero_of_injective_algebraMap (algebraMap K L).injective
  have ok (z : VectorZ ι n) := (QF.solve_iff (nested r z) _ (parameters q)).trans
    (nested_iff ar r z)
  unfold upperRank
  refine best_eq _ _ R (Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.zero,
    (ok _).mpr ⟨X,⟨R,h.keep,rfl⟩,h.le⟩⟩) ?_
  intro a ha hm
  obtain ⟨z,ha⟩ := Bool.and_eq_true_iff.mp ha
  obtain ⟨Z,A,l⟩ := (ok a).mp ha
  obtain ⟨g,hg⟩ := q.orbit Z X
  have k : X.val ≤ move g A.val := by
    rw [← hg,action_val]
    exact (move g).monotone l
  have le := h.least _ (keep_move g A.property.1) k (by
    rw [rk_move,A.property.2]; exact of_decide_eq_true z)
  symm
  apply eq_of_mass _ (neg_le_neg_iff.mp hm)
  simpa only [rk_move,A.property.2] using rk_mono le

/-- The decision predicate that stops the degree search. The first
`s` with no family of `s+1` distinct images is precisely the degree. -/
def stop (r : VectorZ ι n) (s : ℕ) : Bool := !(many r (s+1)).solve

theorem stop_iff (q : Problem K ar r) (s : ℕ) :
    stop r s = true ↔ Nat.card (Fiber ar r) ≤ s := by
  let := charZero_of_injective_algebraMap (algebraMap K L).injective
  let := q.finite
  rw [stop,Bool.not_eq_true',← Bool.not_eq_true,QF.solve_iff _ _ (parameters q),
    many_iff]
  omega

/-- One independent-arrow realization for termination, erased from code.
No independence assumption is made on different packets. -/
theorem halts (r : VectorZ ι n) (zero : euler r (dims ι n - r) = 0) :
    ∃ s, stop r s = true := by
  let R := MvPolynomial (Entry ι n) ℚ
  let F := FractionRing R
  let E := AlgebraicClosure F
  let j := IsScalarTower.toAlgHom ℚ R F
  let k := IsScalarTower.toAlgHom ℚ F E
  have inj : Function.Injective (k.comp j) :=
    (algebraMap F E).injective.comp (IsFractionRing.injective R F)
  let x : Entry ι n → E := (k.comp j) ∘ MvPolynomial.X
  have hi : AlgebraicIndependent ℚ x :=
    (MvPolynomial.algebraicIndependent_X _ _).map' inj
  have q : Problem ℚ (unpack x) r := ⟨by rw [entries_unpack]; exact hi,zero⟩
  exact ⟨_,(stop_iff q _).mpr le_rfl⟩

/-- Only balanced ranks have a geometric interpretation here.
The zero fallback is not used in the recursion on balanced ranks. -/
def degree (r : VectorZ ι n) : ℕ :=
  if h : euler r (dims ι n - r) = 0 then Nat.find (halts r h) else 0

theorem degree_eq (q : Problem K ar r) : degree r = Nat.card (Fiber ar r) := by
  rw [degree,dite_eq_left q.zero,Nat.find_eq_iff]
  exact ⟨(stop_iff q _).mpr le_rfl,fun s lt h => (not_le_of_gt lt) ((stop_iff q s).mp h)⟩

/-- A deterministic reduction on rank vectors. The geometric proofs use
true cardinalities only to prove correctness of the computed degree. -/
def reduce (r : VectorZ ι n) : VectorZ ι n × ℕ × ℕ :=
  let a := meetRank r
  let α := lowerRank r (dims ι n - (r + r - a))
  let y := upperRank r (a+α) - r
  let t := α+y
  let β := α-a-y
  nextRank t β (degree r) (degree t) (degree (t-β)) (degree (t+β))

variable [IsAlgClosed K]

theorem reduce_step (q : Problem K ar r) [Nontrivial (Fiber ar r)] :
    Step K ar r (reduce r).1 (reduce r).2.1 (reduce r).2.2 := by
  obtain ⟨b,m⟩ := q.minimum
  obtain ⟨X,Y,e⟩ := m.attains
  obtain ⟨U,R,w⟩ := window_exists q.free X.property.1 Y.property.1
  have h := X.balanced q.zero
  have p := Y.balanced q.zero
  have hm := nearest q m e
  have hl := greatest q (X := X) w.low
  have hu := least q (X := X) w.high
  let t := rk U + (rk R-r)
  let β := rk U - (r-b) - (rk R-r)
  have ct : core X.val Y.val U R = β := by
    rw [core,show shift X.val Y.val = b from e]
    unfold β
    abel
  have ht : Problem K ar t := by
    obtain ⟨lo,up⟩ := swap_cuts q.free h p w
    have hr := cut_rk lo up
    rw [X.property.2] at hr
    exact ⟨q.free,by
      have hz := (swap_zero q.free h p w).1.zero
      rw [hr] at hz
      exact hz⟩
  have iso : Isotropic t β := by
    have hz := core_table q.free h p (Y.property.2.trans X.property.2.symm) w
    dsimp only at hz
    rw [ct,X.property.2] at hz
    exact ⟨hz.1,hz.2.1,hz.2.2⟩
  have neg : Problem K ar (t-β) := Way.lower.problem ht iso
  have pos : Problem K ar (t+β) := Way.upper.problem ht iso
  have eq : reduce r = advance ar r t β := by
    dsimp only [reduce]
    rw [hm,show r+r-rk (X.val ⊓ Y.val) = rk (X.val ⊔ Y.val) by
      rw [rk_sup,X.property.2,Y.property.2],hl,hu,e.ranks.1]
    change nextRank t β (degree r) (degree t) (degree (t-β)) (degree (t+β)) = _
    rw [degree_eq q,degree_eq ht,degree_eq neg,degree_eq pos]
    rfl
  rw [eq]
  exact window_step q m e w

/-- Recover the levels inner first. In the correctness proof one unit
of fuel per point suffices, as the actual reduced degree decreases. -/
def run : ℕ → VectorZ ι n → List (ℕ × ℕ)
  | 0, _ => []
  | fuel+1, r =>
    if degree r ≤ 1 then [] else
      let s := reduce r
      restore s.2.1 s.2.2 (run fuel s.1)

open Wreath

theorem run_tower (q : Problem K ar r) (pos : 0 < Nat.card (Fiber ar r))
    (fuel : ℕ) (h : Nat.card (Fiber ar r) ≤ fuel) :
    Tower (action K ar r) (run fuel r) := by
  induction fuel generalizing r with
  | zero => omega
  | succ fuel ih =>
    rw [run,degree_eq q]
    split
    · rename_i le
      obtain ⟨small,⟨X⟩⟩ := Nat.card_eq_one_iff_unique.mp
        (show Nat.card (Fiber ar r) = 1 by omega)
      exact .point ⟨X,fun _ => small.elim _ _⟩
    rename_i gt
    have : Nontrivial (Fiber ar r) := by
      rcases subsingleton_or_nontrivial (Fiber ar r) with s|t
      · exact (gt (Nat.card_eq_one_iff_unique.mpr
          ⟨s,(Nat.card_pos_iff.mp pos).1⟩).le).elim
      exact t
    obtain ⟨p,more,less,_,_,_,_,lift⟩ := reduce_step q
    exact (lift _ (ih p more (by omega))).2

/-- Packet solver. An empty tower has different meanings in degrees zero
and one, so the degree is always included. -/
def classify (r : VectorZ ι n) : ℕ × List (ℕ × ℕ) :=
  let d := degree r
  (d,run d r)

theorem classify_packet (q : Problem K ar r) :
    (classify r).1 = Nat.card (Fiber ar r) ∧
    (0 < (classify r).1 → Tower (action K ar r) (classify r).2) := by
  refine ⟨degree_eq q,fun h => run_tower q ?_ (degree r) (degree_eq q).symm.le⟩
  exact h.trans_eq (degree_eq q)

end ThreePlane.Exchange.Algorithm
