import ThreeGlobal.ExchangeSolve
import ThreeGlobal.ExchangeCompressed
import ThreeGlobal.ExchangePairSystem

open ThreePlane.Compute ThreePlane.Compute.QF ThreePlane.Compute.Code

namespace Independent
#check @compactSystems_iff
#check @Code.solve_iff
#check @QF.solve_iff
#print axioms compactSystems_iff
#print axioms Code.solve_iff
#print axioms Code.yes_iff
#print axioms Code.no_iff
#print axioms QF.solve_iff

def one : Fin 4 → Fin 2 → ℕ := fun _ j => if j = 0 then 1 else 0
def fourLines (b c : ℕ) := pairFormula 4 2 one b c

def branches {T σ : Type} : QF T σ → ℕ
  | .truth | .eq0 _ | .ne0 _ => 1
  | .falsity => 0
  | .and p q => branches p * branches q
  | .or p q => branches p + branches q

theorem branches_eq {T σ : Type} (p : QF T σ) :
    p.systems.length = branches p := by
  simp only [systems, List.length_map]
  induction p with
  | truth | falsity | eq0 | ne0 => rfl
  | or p q hp hq => simp [branches, DNF.clauses, hp, hq]
  | and p q hp hq =>
    rw [branches, ← hp, ← hq, DNF.clauses]
    generalize DNF.clauses p = a
    induction a with
    | nil => simp
    | cons b a ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]
      rw [Nat.succ_mul, Nat.add_comm]

def counts (b c : ℕ) :=
  (branches (fourLines b c), (fourLines b c).compactSystems.map List.length)

#eval counts 0 0
#eval counts 0 1
#eval counts 1 1
#eval counts 2 1
#eval counts 0 2
#eval counts 1 2
#eval counts 2 2
#eval counts 3 2
#guard counts 0 0 == (1, [0])
#guard counts 0 1 == (1296, [25])
#guard counts 1 1 == (576, [10])
#guard counts 2 1 == (36, [9])
#guard counts 0 2 == (53747712, [49])
#guard counts 1 2 == (10616832, [19])
#guard counts 2 2 == (41472, [17])
#guard counts 3 2 == (0, [])
#guard (compactSystems (T := Unit) (σ := Unit) (.or (.ne0 1) (.ne0 (-1)))).map List.length
  == [1]
#guard (compactSystems (T := Unit) (σ := Unit) (.or (.eq0 0) (.ne0 0))).map List.length
  == [1,1]

def o := Raw.ops (RF.ops Unit) Unit
def z := Raw.var (RF.ops Unit) ()
def t : Uni Unit := Raw.con (RF.param ())
def sq : Term Unit Unit := .var () * .var () - .par ()
def rootWitness : Yes [sq] :=
  (o.add (o.mul z z) (o.mul (o.num (-1)) t), fun _ => z, fun _ => o.num 1)

#guard checkYes [sq] rootWitness
#guard !checkYes [sq] (z, fun _ => z, fun _ => o.num 1)
#guard !checkYes [sq] (o.num 1, fun _ => z, fun _ => rootWitness.1)
#guard !checkYes ([] : List (Term Unit Unit)) ([], fun _ => [], fun _ => [])
#guard !nonconstant (o.add (o.add z (o.num 3)) (o.mul z (o.num (-1))))

def contradiction : List (Term Unit Unit) := [.var (), 1 - .var ()]
#guard checkNo contradiction (fun _ => o.num 1)
#guard !checkNo contradiction (fun _ => o.num 0)
#guard !checkNo [sq] (fun _ => o.num 1)
#guard !checkNo ([] : List (Term Unit Unit)) (fun _ => [])

def zeroDen : RF Bool := ([([], 1)], [([false,true],1),([true,false],-1)])
#guard (RF.ops Bool).eq zeroDen ((RF.ops Bool).num 1)
#guard !(RF.ops Bool).eq zeroDen ((RF.ops Bool).num 0)
#guard (Raw.ops integers Bool).eq [([false,true],2),([true,false],-2)] []
#guard !(Raw.ops integers Bool).eq [([false,true],2),([true,false],-3)] []

def wins (k : ℕ) (n : ℕ) := n == k
#eval Search.race (wins 3) (wins 8) (by exact ⟨3, rfl⟩)
#eval Search.race (wins 8) (wins 3) (by exact ⟨3, rfl⟩)

def emptyWitness : Yes ([] : List (Term Unit Unit)) := (z, fun _ => [], fun _ => [])
#guard checkYes ([] : List (Term Unit Unit)) emptyWitness
#eval (Encodable.encode emptyWitness).log2
#eval (Encodable.encode rootWitness).log2
end Independent
