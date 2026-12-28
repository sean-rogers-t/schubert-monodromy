import ThreeGlobal.ExchangeEliminateCost
import checks.PartitionConsumer

/- An independent cap argument and applications of the decision-call bounds. -/
namespace PartitionBounded

open ThreePlane ThreePlane.Frame ThreePlane.Bridge ThreePlane.Profile ThreePlane.Duality
open ThreePlane.Compute ThreePlane.Compute.Eliminate ThreePlane.Exchange.Wreath
open ThreePlane.Compute.PairSystem ThreePlane.Compute.Normal
open OrdinarySchubert.Partitions

section Cap
variable {T σ ι E : Type} [Field E] {n k m : ℕ}

theorem distinct_rows {A : Mat E n k} {s : Fin k → Fin n} (h : Pivots A s) :
    Function.Injective s := by
  intro i j e
  by_contra hne
  have one := h i i
  rw [e,h j i,ite_eq_right (Ne.symm hne),ite_eq_left rfl] at one
  exact zero_ne_one one

/-- A concrete overlap of normalized charts in the full two-plane.
An equality between the two counts would already be false in this example. -/
theorem overlap (L : Type) [Field L] :
    ∃ A B : Mat L 2 2, A ≠ B ∧ cols A = cols B ∧
      (∃ s, Pivots A s) ∧ (∃ s, Pivots B s) := by
  let B : Mat L 2 2 := Matrix.of fun i j => if i = j then 0 else 1
  have square : B * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B,Matrix.mul_apply,Fin.sum_univ_two]
  have ne : (1 : Mat L 2 2) ≠ B := by
    intro e
    have d := congrArg (fun M : Mat L 2 2 => M 0 0) e
    simp [B] at d
  refine ⟨1,B,ne,le_antisymm ?_ ?_,⟨id,?_⟩,fun i => if i = 0 then 1 else 0,?_⟩
  · simpa only [square] using columns_le B B
  · simpa only [Matrix.one_mul] using columns_le (1 : Mat L 2 2) B
  · intro i j
    change (1 : Mat L 2 2) i j = _
    exact Matrix.one_apply
  intro i j
  fin_cases i <;> fin_cases j <;> simp [B]

variable [IsAlgClosed E] [CharZero E] [Fintype σ] [Encodable σ] [DecidableEq σ]

/-- No finiteness premise is needed for the finite/cofinite alternative. -/
theorem projected (x : T → E) (p : QF T σ) (i : σ) :
    ∃ B : Finset E, B.card ≤ mass i (reduce (rest i) p) ∧
      ((∀ u, QF.Holds x u p → u i ∈ B) ∨
       ∀ z, z ∉ B → ∃ u, QF.Holds x u p ∧ u i = z) := by
  classical
  let y : σ → E := fun _ => 0
  obtain ⟨h,nz,bd,stable⟩ := exceptions i x y (reduce (rest i) p)
  let B := h.roots.toFinset
  have avoids (z) (e : z ∉ B) : h.eval z ≠ 0 :=
    fun hz => e (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nz).mpr hz))
  refine ⟨B,(Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' h).trans bd),?_⟩
  by_cases test : ∃ u, QF.Holds x u p ∧ u i ∉ B
  · obtain ⟨u,hu,free⟩ := test
    right
    intro z hz
    have atU := (Eliminate.image_iff i x y p (u i)).mpr ⟨u,hu,rfl⟩
    have atZ := (stable _ _ (avoids _ free) (avoids _ hz)).mp atU
    obtain ⟨w,hw,eq⟩ := (Eliminate.image_iff i x y p z).mp atZ
    exact ⟨w,hw,eq⟩
  exact .inl (fun u hu => by_contradiction fun e => test ⟨u,hu,e⟩)

variable [Fintype ι] [Encodable ι] {a : ι → Fin k → ℕ}

/-- The charts give a surjection to solutions and an injection into
solution/pivot pairs. Count the frame set only for an upper bound.
No call to finite_frames, finite_model, finite_projection or box_bound. -/
theorem chart_bounds (hn : n = k+m) (x : ↥(strictIndices ι n) → E)
    (h : (solutions (flagFrame x) a m).Finite) :
    let Ω := ↥(solutions (flagFrame x) a m)
    let Y := {u : Coords n k → E // QF.Holds x u (Normal.planes n m a)}
    Finite Y ∧ Nat.card Ω ≤ Nat.card Y ∧
      Nat.card Y ≤ Nat.card Ω * n^k ∧ Nat.card Y ≤ Normal.ceiling n m a := by
  classical
  let Ω := ↥(solutions (flagFrame x) a m)
  let p := Normal.planes n m a
  let Y := {u : Coords n k → E // QF.Holds x u p}
  have aux (u : Y) := (Normal.holds_iff (a := a) hn x u.val).mp u.property
  let read : Y → Ω := fun u => ⟨cols (Normal.mat u.val),(aux u).1⟩
  let chart : Y → Ω × (Fin k → Fin n) := fun u => (read u,(aux u).2.choose)
  have hinj : Function.Injective chart := by
    intro u v e
    have he : read u = read v := congrArg Prod.fst e
    have hs : (aux u).2.choose = (aux v).2.choose := congrArg Prod.snd e
    exact Subtype.ext (mat_injective (normalized_unique (aux u).2.choose_spec
      (hs.symm ▸ (aux v).2.choose_spec) (congrArg Subtype.val he)))
  let : Finite Ω := h
  let fin : Finite Y := Finite.of_injective _ hinj
  have onto : Function.Surjective read := by
    intro P
    obtain ⟨A,ha,hp⟩ := normalized_exists P.val P.property.1
    let u : Coords n k → E := fun ij => A ij.1 ij.2
    have hu : QF.Holds x u p := (Normal.holds_iff hn x u).mpr ⟨ha.symm ▸ P.property,hp⟩
    exact ⟨⟨u,hu⟩,Subtype.ext ha⟩
  have upper := Nat.card_le_card_of_injective chart hinj
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fin,Nat.card_fin] at upper
  refine ⟨fin,Nat.card_le_card_of_surjective read onto,upper,?_⟩
  have cover (i : Coords n k) :
      ∃ B : Finset E, B.card ≤ mass i (reduce (rest i) p) ∧ ∀ u : Y, u.val i ∈ B := by
    obtain ⟨B,cap,some | all⟩ := projected x p i
    · exact ⟨B,cap,fun u => some u.val u.property⟩
    obtain ⟨t,_,outside⟩ := Set.infinite_univ.exists_notMem_finite
      ((Set.finite_range (fun u : Y => u.val i)).union B.finite_toSet)
    obtain ⟨u,hu,eq⟩ := all t (fun ht => outside (.inr ht))
    exact (outside (.inl ⟨⟨u,hu⟩,eq⟩)).elim
  choose B b hB using cover
  let locate : Y → ∀ i, ↥(B i) := fun u i => ⟨u.val i,hB i u⟩
  have inj : Function.Injective locate := by
    intro u v e
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun e i))
  refine (Nat.card_le_card_of_injective locate inj).trans ?_
  rw [Nat.card_eq_fintype_card,Fintype.card_pi]
  simp only [Fintype.card_coe]
  exact Finset.prod_le_prod (fun i _ => b i)

set_option maxHeartbeats 800000 in
theorem degree_cap (K : Type) [Field K] [CharZero K] (s : Shape a n m) :
    genericDegree K n m a ≤ Normal.ceiling n m a := by
  obtain ⟨_,lo,_,hi⟩ := chart_bounds (a := a) s.size
    ((algebraMap (CellField K ι n) (ThreePlane.Place.Generic K ι n)) ∘ cellVariables K ι n)
    (geometric_cell_finite K s).1
  exact lo.trans hi

end Cap

theorem bounded_correct : Correct classifyBounded Answer.invalid Answer.zero Answer.positive := by
  rw [show classifyBounded = Compute.classify from
    funext fun k => funext fun m => funext (classifyBounded_eq k m)]
  exact correct

theorem measured_correct :
    Correct (fun k m l => (measuredRaw k m l).1) Answer.invalid Answer.zero Answer.positive := by
  rw [show (fun k m l => (measuredRaw k m l).1) = classifyBounded from
    funext fun k => funext fun m => funext (measured_eq k m)]
  exact bounded_correct

def query (c : List ℕ) (i t : ℕ) := decide (t ≤ c[i]?.getD 0)

#guard separate 4 6 (query [6,0,24,0,6]) == (.positive 6 [(4,2)],13)
#guard separate 4 6 (query [6,0,6,0,24]) == (.positive 6 [(2,1),(3,1)],13)
#guard separate 4 0 (query []) == (.zero,0)
#guard separate 8 1 (query [1]) == (.positive 1 [],1)
#guard measuredRaw 0 1 [[],[]] == (.positive 1 [],1)
#guard measuredRaw 1 1 [[0,1]] == (.invalid (.height 0 2 1),0)
#guard classifyBounded 0 0 [] == .positive 1 []
#guard classifyBounded 1 0 [[0],[],[]] == .positive 1 []
#guard measuredRaw 1 0 [] == (.positive 1 [],2)
#guard classifyBounded 2 2 [[1,2],[1]] == .invalid (.increase 0 0 1 1 2)

def y : Term Unit Unit := .var ()
def t : Term Unit Unit := .par ()
#guard !decideFormula (.and (.eq0 y) (.ne0 y))
#guard decideFormula (.and (.eq0 (y - t)) (.ne0 y))
#guard decideFormula (.and (.eq0 (t * y - 1)) (.ne0 y))
#guard !decideFormula (.and (.eq0 ((t - t) * y - 1)) (.ne0 y))
#guard box (.eq0 y) == 1
#guard box (.ne0 y) == 1

#print axioms overlap
#print axioms degree_cap
#print axioms separate_spec
#print axioms estimate
#print axioms bounded_correct
#print axioms measured_correct
end PartitionBounded

/- Traverse non-theorem project definitions. The previous algorithm is a
positive control for detection of the certificate search. -/
open Lean in
set_option maxHeartbeats 1500000 in
run_cmd do
  let env ← getEnv
  let ker := env.checked.get
  let project := [`ThreeGlobal,`ThreePlane,`ThreeBridge,`ThreeCover,`ThreeFlags,`Schubert,`ThreeTest]
  let ref := ``ThreePlane.Compute.classify
  let bounded := ``ThreePlane.Compute.Eliminate.classifyBounded
  let measured := ``ThreePlane.Compute.Eliminate.measuredRaw
  for root in [ref,bounded,measured] do
    let mut todo : Array Name := #[root]
    let mut seen : NameSet := {}
    while let some n := todo.back? do
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some ci := ker.find? n | throwError "missing {n}"
      if ci.isTheorem then continue
      let localDef := match env.getModuleIdxFor? n with
        | some idx => project.any (·.isPrefixOf env.header.moduleNames[idx.toNat]!)
        | none => (`PartitionBounded).isPrefixOf n
      unless localDef do continue
      if ci.isAxiom || ci.isUnsafe || ci.isPartial then throwError "invalid project helper {n}"
      for dep in ci.getUsedConstantsAsSet do
        unless seen.contains dep do todo := todo.push dep
    let controls := [``ThreePlane.Compute.QF.solve,``ThreePlane.Compute.Search.race,
      ``ThreePlane.Compute.count,``Nat.find]
    let boundedSteps := [``ThreePlane.Compute.Eliminate.binary,``ThreePlane.Compute.Normal.ceiling,
      ``ThreePlane.Compute.Eliminate.decideFormula]
    if root == ref then
      unless controls.all (fun n => seen.contains n) do throwError "incomplete control {root}"
    else
      if (ref :: controls).any (fun n => seen.contains n) then throwError "unexpected search {root}"
      unless boundedSteps.all (fun n => seen.contains n) do throwError "missing bounded stages {root}"
    logInfo m!"{root} checked {seen.size} names including the project boundary"
