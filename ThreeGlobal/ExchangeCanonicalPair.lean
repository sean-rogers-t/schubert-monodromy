module

public import ThreeGlobal.ExchangeCanonicalPairFrames

/-!
# Exact models of Schubert solutions and ordered pairs

Each side has one matrix of coordinates, with the first invertible row
minor fixed to the identity. Column space gives a bijection for every
flag parameter. For geometric parameters the models are finite and the
numbers of assignments give the degree and each ordered pair count.
-/

@[expose] public section
namespace ThreePlane.Compute.Normal

open Module ThreePlane.Frame ThreePlane.Place ThreePlane.Duality ThreePlane.Bridge
open ThreePlane.Exchange.Wreath PairSystem

variable {ι E σ : Type} [Field E] [Fintype ι] [Encodable ι]
variable {n k m : ℕ} {a : ι → Fin k → ℕ}

def solutionChart (m : ℕ) (a : ι → Fin k → ℕ)
    (A : Mat (Term ↥(strictIndices ι n) σ) n k) : QF ↥(strictIndices ι n) σ :=
  .and (solutionTest m a A) (canonicalTest A)

theorem solutionChart_iff (hn : n = k + m) (x : ↥(strictIndices ι n) → E)
    (y : σ → E) (A : Mat (Term ↥(strictIndices ι n) σ) n k) :
    QF.Holds x y (solutionChart m a A) ↔
      cols (A.map (Term.eval x y)) ∈ solutions (flagFrame x) a m ∧
      Canonical (A.map (Term.eval x y)) := by
  rw [solutionChart,QF.Holds,solutionTest_iff hn,canonicalTest_iff]
  exact Iff.rfl

def singleModel (n m : ℕ) (a : ι → Fin k → ℕ) :
    QF ↥(strictIndices ι n) (Coords n k) :=
  solutionChart m a (Matrix.of fun i j => .var (i,j))

theorem singleModel_iff (hn : n = k + m) (x : ↥(strictIndices ι n) → E)
    (y : Coords n k → E) :
    QF.Holds x y (singleModel n m a) ↔
      cols (mat y) ∈ solutions (flagFrame x) a m ∧ Canonical (mat y) :=
  solutionChart_iff hn x y _

noncomputable def singleModelEquiv (hn : n = k + m) (x : ↥(strictIndices ι n) → E)
    (a : ι → Fin k → ℕ) :
    {y : Coords n k → E // QF.Holds x y (singleModel n m a)} ≃
      ↥(solutions (flagFrame x) a m) := by
  let Y := {y : Coords n k → E // QF.Holds x y (singleModel n m a)}
  have good (y : Y) := (singleModel_iff hn x _).mp y.property
  let f : Y → ↥(solutions (flagFrame x) a m) :=
    fun y => ⟨cols (mat y.val),(good y).1⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro y z h
    exact Subtype.ext (mat_injective ((good y).2.unique (good z).2 (congrArg Subtype.val h)))
  intro P
  obtain ⟨A,e,c⟩ := canonical_exists P.val P.property.1
  let y : Coords n k → E := fun z => A z.1 z.2
  have hy : QF.Holds x y (singleModel n m a) :=
    (singleModel_iff hn x y).mpr ⟨show cols A ∈ _ from e.symm ▸ P.property,c⟩
  exact ⟨⟨y,hy⟩,Subtype.ext e⟩

def pairTerms (T : Type) (n k : ℕ) (side : Bool) :
    Mat (Term T (Bool × Coords n k)) n k :=
  Matrix.of fun i j => .var (side,i,j)

def pairMat (y : Bool × Coords n k → E) (side : Bool) : Mat E n k :=
  mat fun z => y (side,z)

def pairModel (n m : ℕ) (a : ι → Fin k → ℕ) (b : ℕ) :
    QF ↥(strictIndices ι n) (Bool × Coords n k) :=
  let A := pairTerms ↥(strictIndices ι n) n k false
  let B := pairTerms ↥(strictIndices ι n) n k true
  .and (solutionChart m a A) (.and (solutionChart m a B)
    (.and (.rankGE (A.fromCols B) (k+b)) (.rankLE (A.fromCols B) (k+b))))

theorem pairModel_iff (hn : n = k + m) (x : ↥(strictIndices ι n) → E)
    (y : Bool × Coords n k → E) (b : ℕ) :
    QF.Holds x y (pairModel n m a b) ↔
      (cols (pairMat y false) ∈ solutions (flagFrame x) a m ∧ Canonical (pairMat y false)) ∧
      (cols (pairMat y true) ∈ solutions (flagFrame x) a m ∧ Canonical (pairMat y true)) ∧
      k - finrank E ↥(cols (pairMat y false) ⊓ cols (pairMat y true)) = b := by
  have side (t : Bool) :
      (pairTerms _ n k t).map (Term.eval x y) = pairMat y t := rfl
  simp only [pairModel,QF.Holds,solutionChart_iff hn,QF.holds_rankGE,QF.holds_rankLE,
    map_join,side]
  refine and_congr_right fun hA => and_congr_right fun hB => ?_
  rw [← le_antisymm_iff,join_distance _ _ hA.1.1 hB.1.1,Nat.add_left_cancel_iff,eq_comm]

/-- Column space on each side gives a bijection, with no assumption of
genericity, finiteness, or a positive distance. -/
noncomputable def pairModelEquiv (hn : n = k + m) (x : ↥(strictIndices ι n) → E)
    (a : ι → Fin k → ℕ) (b : ℕ) :
    {y : Bool × Coords n k → E // QF.Holds x y (pairModel n m a b)} ≃
      PairType (flagFrame x) a m b := by
  let Y := {y : Bool × Coords n k → E // QF.Holds x y (pairModel n m a b)}
  have good (y : Y) := (pairModel_iff hn x _ b).mp y.property
  let f : Y → PairType (flagFrame x) a m b := fun y =>
    ⟨(⟨cols (pairMat y.val false),(good y).1.1⟩,
      ⟨cols (pairMat y.val true),(good y).2.1.1⟩),(good y).2.2⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro y z h
    have fst : pairMat y.val false = pairMat z.val false :=
      (good y).1.2.unique (good z).1.2 (congrArg (fun p => p.val.1.val) h)
    have snd : pairMat y.val true = pairMat z.val true :=
      (good y).2.1.2.unique (good z).2.1.2 (congrArg (fun p => p.val.2.val) h)
    apply Subtype.ext
    funext ⟨t,i,j⟩
    cases t
    · exact congrArg (fun A => A i j) fst
    · exact congrArg (fun A => A i j) snd
  intro p
  obtain ⟨A,eA,cA⟩ := canonical_exists p.val.1.val p.val.1.property.1
  obtain ⟨B,eB,cB⟩ := canonical_exists p.val.2.val p.val.2.property.1
  let y : Bool × Coords n k → E :=
    fun z => if z.1 then B z.2.1 z.2.2 else A z.2.1 z.2.2
  have hy : QF.Holds x y (pairModel n m a b) := by
    rw [pairModel_iff hn,show pairMat y false = A from rfl,
      show pairMat y true = B from rfl,eA,eB]
    exact ⟨⟨p.val.1.property,cA⟩,⟨p.val.2.property,cB⟩,p.property⟩
  exact ⟨⟨y,hy⟩,Subtype.ext (Prod.ext (Subtype.ext eA) (Subtype.ext eB))⟩

variable (K : Type) [Field K]

theorem singleModel_finite [CharZero K] (s : Shape a n m) :
    {y : Coords n k → Generic K ι n |
      QF.Holds ((algebraMap (CellField K ι n) (Generic K ι n)) ∘
        cellVariables K ι n) y (singleModel n m a)}.Finite := by
  let x := (algebraMap (CellField K ι n) (Generic K ι n)) ∘ cellVariables K ι n
  let : Finite ↥(solutions (flagFrame x) a m) := (geometric_cell_finite K s).1
  let e := singleModelEquiv s.size x a
  exact Finite.of_injective e e.injective

theorem singleModel_card (s : Shape a n m) :
    Nat.card {y : Coords n k → Generic K ι n //
      QF.Holds ((algebraMap (CellField K ι n) (Generic K ι n)) ∘
        cellVariables K ι n) y (singleModel n m a)} = genericDegree K n m a :=
  Nat.card_congr (singleModelEquiv s.size ((algebraMap (CellField K ι n) (Generic K ι n)) ∘
    cellVariables K ι n) a)

theorem pairModel_finite [CharZero K] (s : Shape a n m) (b : ℕ) :
    {y : Bool × Coords n k → Generic K ι n |
      QF.Holds ((algebraMap (CellField K ι n) (Generic K ι n)) ∘
        cellVariables K ι n) y (pairModel n m a b)}.Finite := by
  let x := (algebraMap (CellField K ι n) (Generic K ι n)) ∘ cellVariables K ι n
  let : Finite ↥(solutions (flagFrame x) a m) := (geometric_cell_finite K s).1
  let e := pairModelEquiv s.size x a b
  exact Finite.of_injective e e.injective

theorem pairModel_card (s : Shape a n m) (b : ℕ) :
    Nat.card {y : Bool × Coords n k → Generic K ι n //
      QF.Holds ((algebraMap (CellField K ι n) (Generic K ι n)) ∘
        cellVariables K ι n) y (pairModel n m a b)} = pairCount K n m a b :=
  Nat.card_congr (pairModelEquiv s.size ((algebraMap (CellField K ι n) (Generic K ι n)) ∘
    cellVariables K ι n) a b)

end ThreePlane.Compute.Normal
