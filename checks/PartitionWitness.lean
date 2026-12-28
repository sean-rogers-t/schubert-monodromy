import ThreeGlobal.ExchangeDegreeProof

open ThreePlane.Compute ThreePlane.Compute.Code ThreePlane.Compute.Row
open ThreePlane.Frame ThreePlane.Exchange.Wreath
/-!
Degree proof for the single box on Gr(1,2). The generic line has vector (1,t).
The fresh witness coordinate Z takes different values at roots of h = X²(X - 1).
The compact rank clause is Z(y + Zx) - 1, where (x,y) = (1,t)/(2t²).
With Z = t(1 - 3X²), the quotient is 9(X+1)/2.
For two solutions the incidence equations Fᵢ = xᵢ t - yᵢ give
  x₀ y₁ - y₀ x₁ = x₁ F₀ - x₀ F₁.
Multiplying by B gives the three multipliers of a unit ideal certificate.
-/
namespace DegreeReview.Flag

attribute [local instance] Row.strictEncodable Row.strictDecidable

def a (_ _ : Fin 1) := 1
theorem shape : Shape a 2 1 := by
  refine ⟨rfl,fun _ _ _ _ => le_rfl,fun _ _ => le_rfl,?_⟩
  simp [a]

abbrev T := ↥(strictIndices (Fin 1) 2)
def t : T := ⟨(0,0,1),by change (0 : Fin 2) < 1; decide⟩
def c (n : ℤ) : RF T := (RF.ops T).num n
def h : Uni T := [([(),(),()],c 1),([(),()],c (-1))]
abbrev V (d : ℕ) := Option (Vars 2 1 d)
def xyz : V 1 → Uni T
  | none => let w : RF T := ([([t],1)], Raw.con 1)
            [([],w),([(),()],([([t],-3)],Raw.con 1))]
  | some (_,r,_) =>
    let w := if r = 0 then [t,t] else [t]
    Raw.con (Raw.con 1, [(w,2)])

def quotient : Uni T :=
  [([], (Raw.con 9,Raw.con 2)),([()], (Raw.con 9,Raw.con 2))]

abbrev lo := system 2 1 a 1 none
abbrev hi := system 2 1 a 2 none

def yesFor (p : List (Term T (V 1))) : Yes p := (h,xyz,fun i => if i.val = 0 then quotient else [])
def x (p : Fin 2) : Term T (V 2) := .var (some (p,0,0))
def y (p : Fin 2) : Term T (V 2) := .var (some (p,1,0))
def Z : Term T (V 2) := .var none
def L (p : Fin 2) := y p + Z * x p
def B := Z * L 0 * L 1
def noFor (p : List (Term T (V 2))) : No p := fun i => multi (match i.val with
  | 0 => -1
  | 1 => B * x 1
  | _ => -(B * x 0))

abbrev yes := yesFor lo
abbrev no := noFor hi
def cert : DegreeProof 2 1 a := ⟨1,yes,no⟩

#eval (lo.length,hi.length,cert.verify)
#eval (List.ofFn cert.distances,cert.histogram 0,cert.histogram 1,cert.result)
#eval checkYes lo (h,xyz,fun _ => [])
#eval checkNo hi (fun _ => [])

/- Normalize finite enumerations by proof before kernel evaluation. -/
private theorem sortedFin (n : ℕ) : Encodable.sortedUniv (Fin n) = List.finRange n :=
  Fin.sort_univ n
private theorem sortedSum : Encodable.sortedUniv (Fin 1 ⊕ Fin 1) = [.inl 0,.inr 0] := by
  have eq : ([.inl 0,.inr 0] : List (Fin 1 ⊕ Fin 1)).toFinset = Finset.univ := by
    ext i
    cases i <;> simp [Subsingleton.elim (α := Fin 1) _ 0]
  unfold Encodable.sortedUniv
  rw [← eq]
  exact (List.toFinset_sort _ (by decide)).mpr (by decide +kernel)

private theorem sortedPair :
    Encodable.sortedUniv (Fin 1 × Fin (1+1)) = [(0,0),(0,1)] := by
  have eq : ([(0,0),(0,1)] : List (Fin 1 × Fin (1+1))).toFinset = Finset.univ := by
    ext ⟨i,j⟩
    fin_cases i
    fin_cases j <;> decide
  unfold Encodable.sortedUniv
  rw [← eq]
  exact (List.toFinset_sort _ (by decide)).mpr (by decide +kernel)

private theorem sortedPivot :
    Encodable.sortedUniv (Fin 1 ⊕ Fin (min (ThreePlane.prescribedPivots 1 (a 0) 0) 2)) =
    [.inl 0,.inr ⟨0,by decide⟩] := sortedSum

def chooseFrom {M : Type} (l : List M) (r : ℕ) : List (Fin r → M) :=
  (l.sublistsLen r).attach.map fun u i =>
    u.val.get (Fin.cast (List.length_of_sublistsLen u.property).symm i)

private theorem choose_eq (M : Type) [Fintype M] [Encodable M] (r : ℕ) :
    QF.selections M r = chooseFrom (Encodable.sortedUniv M) r := rfl

private theorem all_one {T σ : Type} (f : Fin 1 → QF T σ) :
    QF.all (List.finRange 1) f = (f 0).and .truth := rfl

def verifiedY (p : List (Term T (V 1))) := checkYes p (yesFor p)
def verifiedN (p : List (Term T (V 2))) := checkNo p (noFor p)

set_option pp.maxSteps 180
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

theorem acceptsYes : checkYes lo yes = true := by
  change verifiedY lo = true
  simp only [lo,system,formula,PairSystem.solutionTest,apart,distance,QF.rankGE,QF.rankLE,
    choose_eq, sortedFin, sortedSum, sortedPivot, all_one]
  decide +kernel
theorem acceptsNo : checkNo hi no = true := by
  change verifiedN hi = true
  simp only [hi,system,formula,PairSystem.solutionTest,apart,distance,QF.rankGE,QF.rankLE,
    choose_eq, sortedFin, sortedSum, sortedPivot, all_one]
  decide +kernel

theorem accepted : cert.verify = true := Bool.and_eq_true_iff.mpr ⟨acceptsYes,acceptsNo⟩

private theorem query_eta :
    query T 2 1 1 = fun i => distance T 2 (some (fun _ => i.2)) (anchor i.1) i.1 := rfl

theorem computesDistance : readRow (a := a) (m := 1) yes 0 = 0 := by
  simp only [readRow, Code.inspect, answers, pick, query_eta, distance, anchor, QF.rankGE, QF.rankLE,
    choose_eq, sortedFin, sortedSum, sortedPair]
  decide +kernel

theorem computesHistogram (b : ℕ) : cert.histogram b = if b = 0 then 1 else 0 := by
  have hq : ∀ q : Fin cert.d, cert.distances q = (0 : Fin 2) := by
    change ∀ q : Fin 1, readRow (a := a) (m := 1) yes q = 0
    intro q
    rw [Subsingleton.elim q 0, computesDistance]
  simp only [DegreeProof.histogram, hq, Fin.val_zero]
  change 1 * Fintype.card { _q : Fin 1 // 0 = b } = _
  by_cases e : b = 0 <;> simp [e,eq_comm (a := 0) (b := b)]

theorem computesAnswer : cert.result = .positive 1 [] := by
  rw [DegreeProof.result,funext computesHistogram]
  decide +kernel

theorem computedGeneric : answer (compute shape) = .positive 1 [] :=
  (DegreeProof.sound shape accepted).symm.trans computesAnswer

#print axioms computedGeneric

end DegreeReview.Flag
