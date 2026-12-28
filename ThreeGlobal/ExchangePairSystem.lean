module

public import ThreeGlobal.ExchangePairSystemLinear

/-!
# Polynomial description of a lower bound on a pair count

Two frames for each of c positions must span solution planes at
distance b. For every pair of positions the column space must differ
on at least one side. The number of satisfying assignments is not
used. Their existence is equivalent to having c distinct ordered
pairs, even though each pair has many choices of frame.
-/

@[expose] public section
namespace ThreePlane.Compute

open Module ThreePlane.Frame ThreePlane.Profile ThreePlane.Place ThreePlane.Duality
open ThreePlane.Exchange.Wreath Encodable

/-- (position, side, row, column). The sides are ordered. -/
abbrev PairVars (n k c : ℕ) := Fin c × Bool × Fin n × Fin k

variable {E ι σ : Type} [Field E] {n k m c : ℕ}

namespace PairSystem

variable [Fintype ι] [Encodable ι] {a : ι → Fin k → ℕ}

/-- The frame has rank k and each concatenation with a flag step has
rank at most k + pivot - prescribed intersection. -/
def solutionTest (m : ℕ) (a : ι → Fin k → ℕ)
    (A : Matrix (Fin n) (Fin k) (Term ↥(strictIndices ι n) σ)) :
    QF ↥(strictIndices ι n) σ :=
  .and (.rankGE A k) (.all (sortedUniv ι) fun i =>
    .all (sortedUniv (Fin k)) fun j =>
      let t := prescribedPivots m (a i) j
      .rankLE (A.fromCols (flagTerms σ n i t)) (k + t - (j.val + 1)))

theorem solutionTest_iff (hn : n = k + m)
    (x : ↥(strictIndices ι n) → E) (y : σ → E)
    (A : Matrix (Fin n) (Fin k) (Term ↥(strictIndices ι n) σ)) :
    QF.Holds x y (solutionTest m a A) ↔
      Solution (flagFrame x) a m (cols (A.map (Term.eval x y))) := by
  let U := A.map (Term.eval x y)
  simp only [solutionTest,QF.Holds,QF.holds_rankGE,QF.holds_all,QF.holds_rankLE,
    mem_sortedUniv,true_implies,map_join]
  have hr : k ≤ U.rank ↔ finrank E (cols U) = k := by
    rw [cols_dim]
    have h := U.rank_le_card_width
    rw [Fintype.card_fin] at h
    omega
  rw [Solution,hr]
  refine and_congr_right fun hk => forall_congr' fun i => forall_congr' fun j => ?_
  let t := prescribedPivots m (a i) j
  let V := (flagTerms σ n i t).map (Term.eval x y)
  have f : cols V = steps (flagFrame x) a m i j := flagTerms_cols x y i t
  have h := join_formula U V
  rw [f,hk,steps_dim _ _ hn] at h
  have arith (r d t : ℕ) (e : r + d = k + t) :
      r ≤ k + t - (j.val + 1) ↔ j.val + 1 ≤ d := by omega
  exact arith _ _ _ h

def frame (T : Type) (n k : ℕ) (p : Fin c) (s : Bool) :
    Matrix (Fin n) (Fin k) (Term T (PairVars n k c)) :=
  Matrix.of fun i j => .var (p,s,i,j)

def pointTest (n m : ℕ) (a : ι → Fin k → ℕ) (b : ℕ) (p : Fin c) :
    QF ↥(strictIndices ι n) (PairVars n k c) :=
  let A := frame ↥(strictIndices ι n) n k p false
  let B := frame ↥(strictIndices ι n) n k p true
  .and (solutionTest m a A) (.and (solutionTest m a B)
    (.and (.rankGE (A.fromCols B) (k+b)) (.rankLE (A.fromCols B) (k+b))))

def distinctTest (T : Type) (n k : ℕ) (p q : Fin c) : QF T (PairVars n k c) :=
  let ne (s : Bool) :=
    QF.rankGE ((frame T n k p s).fromCols (frame T n k q s)) (k+1)
  .or (ne false) (ne true)

def matrix (y : PairVars n k c → E) (p : Fin c) (s : Bool) :
    Matrix (Fin n) (Fin k) E :=
  Matrix.of fun i j => y (p,s,i,j)

noncomputable def plane (y : PairVars n k c → E) (p : Fin c) (s : Bool) :=
  cols (matrix y p s)

theorem map_frame {T : Type} (x : T → E) (y : PairVars n k c → E)
    (p : Fin c) (s : Bool) :
    (frame T n k p s).map (Term.eval x y) = matrix y p s := rfl

theorem pointTest_iff (hn : n = k + m)
    (x : ↥(strictIndices ι n) → E) (y : PairVars n k c → E) (b : ℕ) (p : Fin c) :
    QF.Holds x y (pointTest n m a b p) ↔
      Solution (flagFrame x) a m (plane y p false) ∧
      Solution (flagFrame x) a m (plane y p true) ∧
      k - finrank E ↥(plane y p false ⊓ plane y p true) = b := by
  simp only [pointTest,QF.Holds,solutionTest_iff hn,QF.holds_rankGE,QF.holds_rankLE,
    map_join,map_frame,plane]
  refine and_congr_right fun hA => and_congr_right fun hB => ?_
  rw [← le_antisymm_iff,join_distance _ _ hA.1 hB.1,Nat.add_left_cancel_iff,eq_comm]
  exact Iff.rfl

theorem distinctTest_iff {T : Type} (x : T → E) (y : PairVars n k c → E) (p q : Fin c)
    (hp : ∀ s, finrank E (plane y p s) = k) (hq : ∀ s, finrank E (plane y q s) = k) :
    QF.Holds x y (distinctTest T n k p q) ↔
      plane y p false ≠ plane y q false ∨ plane y p true ≠ plane y q true := by
  simp only [distinctTest,QF.Holds,QF.holds_rankGE,map_join,map_frame]
  exact or_congr (join_ne _ _ (hp false) (hq false)) (join_ne _ _ (hp true) (hq true))

end PairSystem

open PairSystem

/-- `c` ordered pairs in distance bin `b`, all distinct as pairs of
planes. Compare positions in increasing order exactly once. -/
def pairFormula (n m : ℕ) [Fintype ι] [Encodable ι] (a : ι → Fin k → ℕ) (b c : ℕ) :
    QF ↥(strictIndices ι n) (PairVars n k c) :=
  .and (.all (sortedUniv (Fin c)) fun p => pointTest n m a b p)
    (.all (sortedUniv (Fin c)) fun p => .all (sortedUniv (Fin c)) fun q =>
      if p < q then distinctTest _ n k p q else .truth)

namespace PairSystem

abbrev PairType (g : ι → Frame E (Fin n)) (a : ι → Fin k → ℕ) (m b : ℕ) :=
  {z : ↥(solutions g a m) × ↥(solutions g a m) //
    k - finrank E ↥(z.1.val ⊓ z.2.val) = b}

variable [Fintype ι] [Encodable ι] {a : ι → Fin k → ℕ} {b : ℕ}

theorem holds_pairFormula (hn : n = k + m) (x : ↥(strictIndices ι n) → E)
    (y : PairVars n k c → E) :
    QF.Holds x y (pairFormula n m a b c) ↔
      (∀ p, Solution (flagFrame x) a m (plane y p false) ∧
        Solution (flagFrame x) a m (plane y p true) ∧
        k - finrank E ↥(plane y p false ⊓ plane y p true) = b) ∧
      ∀ p q, p < q →
        plane y p false ≠ plane y q false ∨ plane y p true ≠ plane y q true := by
  simp only [pairFormula,QF.Holds,QF.holds_all,mem_sortedUniv,true_implies,pointTest_iff hn]
  refine and_congr_right fun h => ?_
  have dim (p : Fin c) (s : Bool) : finrank E (plane y p s) = k := by
    cases s
    · exact (h p).1.1
    · exact (h p).2.1.1
  refine forall_congr' fun p => forall_congr' fun q => ?_
  by_cases hpq : p < q
  · rw [ite_eq_left hpq,distinctTest_iff x y p q (dim p) (dim q)]
    simp [hpq]
  simp [hpq]

/-- A witness need only encode an injection. In particular, this is
not a cardinality comparison between frame tuples and plane tuples. -/
theorem embedding_iff (hn : n = k + m) (x : ↥(strictIndices ι n) → E) :
    (∃ y, QF.Holds x y (pairFormula n m a b c)) ↔
      Nonempty (Fin c ↪ PairType (flagFrame x) a m b) := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨sol,sep⟩ := (holds_pairFormula hn x y).mp hy
    let f : Fin c → PairType (flagFrame x) a m b := fun p =>
      ⟨(⟨plane y p false,(sol p).1⟩,⟨plane y p true,(sol p).2.1⟩),(sol p).2.2⟩
    have sep' (p q : Fin c) (lt : p < q) : f p ≠ f q := by
      intro h
      rcases sep p q lt with a | a
      · exact a (congrArg (fun z => z.val.1.val) h)
      · exact a (congrArg (fun z => z.val.2.val) h)
    refine ⟨⟨f,?_⟩⟩
    intro p q hpq
    rcases lt_trichotomy p q with h | h | h
    · exact (sep' _ _ h hpq).elim
    · exact h
    · exact (sep' _ _ h hpq.symm).elim
  rintro ⟨f⟩
  choose A hA using fun p => matrix_exists (f p).val.1.val (f p).val.1.property.1
  choose B hB using fun p => matrix_exists (f p).val.2.val (f p).val.2.property.1
  let y : PairVars n k c → E :=
    fun z => if z.2.1 then B z.1 z.2.2.1 z.2.2.2 else A z.1 z.2.2.1 z.2.2.2
  have fst (p : Fin c) : plane y p false = (f p).val.1.val := hA p
  have snd (p : Fin c) : plane y p true = (f p).val.2.val := hB p
  refine ⟨y,(holds_pairFormula hn x y).mpr ⟨?_,?_⟩⟩
  · intro p
    rw [fst,snd]
    exact ⟨(f p).val.1.property,(f p).val.2.property,(f p).property⟩
  intro p q hpq
  rw [fst,fst,snd,snd]
  by_contra! h
  exact hpq.ne (f.injective (Subtype.ext (Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))))

end PairSystem

/-- The test for at least c distinct ordered pairs at distance b. All
bounds, including c = 0, b = 0 and b > k, are allowed. -/
theorem pairFormula_iff {a : ι → Fin k → ℕ} [Fintype ι] [Encodable ι]
    (K : Type) [Field K] [CharZero K] (s : Shape a n m) (b c : ℕ) :
    (∃ y, QF.Holds ((algebraMap (CellField K ι n) (Generic K ι n)) ∘
      cellVariables K ι n) y (pairFormula n m a b c)) ↔
      c ≤ pairCount K n m a b := by
  let Ω := PairType (geometricCell K ι n) a m b
  have := (Bridge.geometric_cell_finite K s).1
  let : Fintype Ω := Fintype.ofFinite Ω
  rw [embedding_iff s.size]
  change Nonempty (Fin c ↪ Ω) ↔ c ≤ Nat.card Ω
  rw [Nat.card_eq_fintype_card]
  exact ⟨fun ⟨f⟩ => (Fintype.card_fin c).symm.trans_le
    (Fintype.card_le_of_injective f f.injective),fun h =>
    Function.Embedding.nonempty_of_card_le ((Fintype.card_fin c).trans_le h)⟩

end ThreePlane.Compute
