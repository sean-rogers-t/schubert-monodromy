module

public import ThreeGlobal.ExchangeCompactRanks
public import ThreeGlobal.ExchangeClassifier

/-!
# One row of the ordered-pair distribution, in one system

Give each of c distinct solutions one frame. With no prescription we
test the lower bound c on the degree. With a distance prescription we
test the entire row at the first solution. At c = 0 this is vacuous.
-/

@[expose] public section
namespace ThreePlane.Compute.Row

open Module ThreePlane.Frame ThreePlane.Profile ThreePlane.Place ThreePlane.Duality
open ThreePlane.Exchange.Wreath Encodable PairSystem QF QF.Compact

abbrev Vars (n k c : ℕ) := Fin c × Fin n × Fin k

variable {T E ι : Type} [Field E] {n k m c : ℕ}

def basis (T : Type) (n k : ℕ) (p : Fin c) : Matrix (Fin n) (Fin k) (Term T (Vars n k c)) :=
  Matrix.of fun i j => .var (p,i,j)

def array (y : Vars n k c → E) (p : Fin c) : Matrix (Fin n) (Fin k) E :=
  Matrix.of fun i j => y (p,i,j)

noncomputable def space (y : Vars n k c → E) (p : Fin c) := cols (array y p)

theorem eval_basis (x : T → E) (y : Vars n k c → E) (p : Fin c) :
    (basis T n k p).map (Term.eval x y) = array y p := rfl

def apart (T : Type) (n k : ℕ) (p q : Fin c) : QF T (Vars n k c) :=
  if p < q then rankGE ((basis T n k p).fromCols (basis T n k q)) (k+1) else .truth

def distance (T : Type) (n : ℕ) (r : Option (Fin c → Fin (k+1))) (p q : Fin c) :
    QF T (Vars n k c) :=
  match r with
  | none => .truth
  | some d =>
    if p.val = 0 then
      let A := (basis T n k p).fromCols (basis T n k q)
      .and (rankGE A (k+(d q).val)) (rankLE A (k+(d q).val))
    else .truth

def Fits (r : Option (Fin c → Fin (k+1))) (p q : Fin c) (b : ℕ) : Prop :=
  ∀ d, r = some d → p.val = 0 → b = (d q).val

theorem apart_iff (x : T → E) (y : Vars n k c → E) (p q : Fin c)
    (hp : finrank E (space y p) = k) (hq : finrank E (space y q) = k) :
    Holds x y (apart T n k p q) ↔ (p < q → space y p ≠ space y q) := by
  by_cases h : p < q
  · simp only [apart, h, ite_true, holds_rankGE, map_join, eval_basis, true_implies]
    exact join_ne _ _ hp hq
  simp [apart,h,Holds]

theorem distance_iff (x : T → E) (y : Vars n k c → E)
    (r : Option (Fin c → Fin (k+1))) (p q : Fin c)
    (hp : finrank E (space y p) = k) (hq : finrank E (space y q) = k) :
    Holds x y (distance T n r p q) ↔
      Fits r p q (k - finrank E ↥(space y p ⊓ space y q)) := by
  cases r with
  | none => simp [Fits,distance,Holds]
  | some d =>
    by_cases h : p.val = 0
    · simp only [Fits,distance,h,ite_true,Holds,holds_rankGE,holds_rankLE,map_join,
        eval_basis,Option.some.injEq,forall_eq',true_implies]
      rw [← le_antisymm_iff, join_distance _ _ hp hq,Nat.add_left_cancel_iff,eq_comm]
      exact Iff.rfl
    simp [distance,Fits,h,Holds]

variable [Fintype ι] [Encodable ι] {a : ι → Fin k → ℕ}

def formula (n m : ℕ) (a : ι → Fin k → ℕ) (c : ℕ) (r : Option (Fin c → Fin (k+1))) :
    QF ↥(strictIndices ι n) (Vars n k c) :=
  .and (.all (sortedUniv (Fin c)) fun p => solutionTest m a (basis _ n k p))
    (.all (sortedUniv (Fin c)) fun p => .all (sortedUniv (Fin c)) fun q =>
      .and (apart _ n k p q) (distance _ n r p q))

theorem recognized (n m : ℕ) (a : ι → Fin k → ℕ) (c : ℕ)
    (r : Option (Fin c → Fin (k+1))) : Recognized (formula n m a c r) := by
  refine Recognized.and (Recognized.all fun p _ => solutionTest_recognized m a _)
    (Recognized.all fun p _ => Recognized.all fun q _ => Recognized.and ?_ ?_)
  · unfold apart
    split
    · exact (rankGE_disjunction _ _).recognized
    exact ⟨([],[]),rfl⟩
  · cases r with
    | none => exact ⟨([],[]),rfl⟩
    | some d =>
      simp only [distance]
      split
      · exact (rankGE_disjunction _ _).recognized.and (rankLE_recognized _ _)
      exact ⟨([],[]),rfl⟩

theorem holds_formula (hn : n = k + m) (x : ↥(strictIndices ι n) → E)
    (y : Vars n k c → E) (r : Option (Fin c → Fin (k+1))) :
    Holds x y (formula n m a c r) ↔
      (∀ p, Solution (flagFrame x) a m (space y p)) ∧
      ∀ p q, (p < q → space y p ≠ space y q) ∧
        Fits r p q (k - finrank E ↥(space y p ⊓ space y q)) := by
  simp only [formula,Holds,holds_all,mem_sortedUniv,true_implies,solutionTest_iff hn,
    eval_basis,space]
  refine and_congr_right fun h => forall_congr' fun p => forall_congr' fun q => ?_
  exact and_congr (apart_iff x y p q (h p).1 (h q).1)
    (distance_iff x y r p q (h p).1 (h q).1)

/-- An embedding with a prescribed row of intersection codimensions. -/
def Realizes (g : ι → Frame E (Fin n)) (a : ι → Fin k → ℕ) (m : ℕ)
    (r : Option (Fin c → Fin (k+1))) : Prop :=
  ∃ f : Fin c ↪ ↥(solutions g a m),
    ∀ p q, Fits r p q (k - finrank E ↥((f p).val ⊓ (f q).val))

theorem formula_iff (hn : n = k+m) (x : ↥(strictIndices ι n) → E)
    (r : Option (Fin c → Fin (k+1))) :
    (∃ y, Holds x y (formula n m a c r)) ↔ Realizes (flagFrame x) a m r := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨sol,rows⟩ := (holds_formula hn x y r).mp hy
    let f : Fin c → ↥(solutions (flagFrame x) a m) := fun p => ⟨space y p, sol p⟩
    have inj : Function.Injective f := by
      intro p q h
      have h' : space y p = space y q := congrArg Subtype.val h
      exact le_antisymm (le_of_not_gt (fun lt => (rows q p).1 lt h'.symm))
        (le_of_not_gt (fun lt => (rows p q).1 lt h'))
    exact ⟨⟨f,inj⟩,fun p q => (rows p q).2⟩
  rintro ⟨f,hf⟩
  choose A hA using fun p => matrix_exists (f p).val (f p).property.1
  let y : Vars n k c → E := fun z => A z.1 z.2.1 z.2.2
  have eq (p : Fin c) : space y p = (f p).val := hA p
  refine ⟨y,(holds_formula hn x y r).mpr ⟨?_,?_⟩⟩
  · intro p
    rw [eq]
    exact (f p).property
  intro p q
  rw [eq,eq]
  exact ⟨fun lt h => lt.ne (f.injective (Subtype.ext h)),hf p q⟩

end ThreePlane.Compute.Row
