module

public import ThreeGlobal.ExchangeRootDiff

/-!
# Interleaving polynomial arithmetic with compression

These algorithms take any simplifier that leaves the univariate
polynomial unchanged. Even the scalar in the division-free gcd
is then preserved. No factorization or choice of roots is needed.
-/
@[expose] public section
namespace ThreePlane.Compute.Code.Compact

variable {T σ : Type} [DecidableEq T]
variable (c : Uni T → Uni T)

def evaluate (y : σ → Uni T) : Term T σ → Uni T
  | .lit n => c ((Raw.ops (RF.ops T) Unit).num n)
  | .par i => c (Raw.con (RF.param i))
  | .var i => c (y i)
  | .plus p q => c ((Raw.ops (RF.ops T) Unit).add (evaluate y p) (evaluate y q))
  | .times p q => c ((Raw.ops (RF.ops T) Unit).mul (evaluate y p) (evaluate y q))

def gcdAux : ℕ → Uni T → Uni T → Uni T
  | 0, p, q => if zero p then q else p
  | n+1, p, q =>
    if zero p then q else if zero q then p else
    if deg p = 0 then p else if deg q = 0 then q else
    if deg q ≤ deg p then gcdAux n (c (cancelTop p q)) q
    else gcdAux n p (c (cancelTop q p))

def gcd (p q : Uni T) := gcdAux c (deg p + deg q) p q

def quotAux (q : Uni T) : ℕ → Uni T → Uni T → Uni T
  | 0, _, a => a
  | n+1, p, a =>
    if zero p then a else quotAux q n (c (cancelTop p q)) (c (ExactDivision.advance p q a))

def quot (p q : Uni T) : Uni T := if deg q = 0 then p else quotAux c q (deg p) p []

def minus (p q : Uni T) : Uni T :=
  quot c p (gcd c p (c ((Raw.ops (RF.ops T) Unit).mul (diffU p) q)))

variable {c}
variable (hc : ∀ p, readU (c p) = readU p)

include hc in
theorem evaluate_eq (y : σ → Uni T) (t : Term T σ) :
    readU (evaluate c y t) = readU (uni y t) := by
  induction t <;> simp only [evaluate, hc, uni, Term.run, modelU.add, modelU.mul] at * <;>
    simp_all only

private theorem cancels {p q a b : Uni T} (hp : readU p = readU a) (hq : readU q = readU b) :
    readU (cancelTop p q) = readU (cancelTop a b) := by
  simp only [read_cancelTop,deg_eq,hp,hq]

private theorem steps {p q r a b d : Uni T} (hp : readU p = readU a) (hq : readU q = readU b)
    (hr : readU r = readU d) :
    readU (ExactDivision.advance p q r) = readU (ExactDivision.advance a b d) := by
  simp only [ExactDivision.advance,modelU.add,modelU.mul,read_shift,read_const,read_lead,
    deg_eq,hp,hq,hr]

include hc in
theorem gcdAux_eq (n : ℕ) {p q a b : Uni T} (hp : readU p = readU a)
    (hq : readU q = readU b) :
    readU (gcdAux c n p q) = readU (common n a b) := by
  induction n generalizing p q a b with
  | zero =>
    simp only [gcdAux,common,zero_iff,hp]
    split <;> assumption
  | succ n ih =>
    simp only [gcdAux,common,zero_iff,deg_eq,hp,hq]
    split
    · exact hq
    split
    · exact hp
    split
    · exact hp
    split
    · exact hq
    split
    · exact ih ((hc _).trans (cancels hp hq)) hq
    · exact ih hp ((hc _).trans (cancels hq hp))

include hc in
theorem gcd_eq (p q : Uni T) :
    readU (gcd c p q) = readU (meet p q) :=
  gcdAux_eq hc _ rfl rfl

include hc in
theorem quotAux_eq (n : ℕ) {p q r a b d : Uni T} (hp : readU p = readU a)
    (hq : readU q = readU b) (hr : readU r = readU d) :
    readU (quotAux c q n p r) = readU (ExactDivision.divide b n a d) := by
  induction n generalizing p r a d with
  | zero => exact hr
  | succ n ih =>
    simp only [quotAux,ExactDivision.divide,zero_iff,hp]
    split
    · exact hr
    exact ih ((hc _).trans (cancels hp hq)) ((hc _).trans (steps hp hq hr))

include hc in
theorem minus_eq (p q : Uni T) :
    readU (minus c p q) = readU (removeRoots p q) := by
  let v := (Raw.ops (RF.ops T) Unit).mul (diffU p) q
  have h : readU (gcd c p (c v)) = readU (RootDiff.modulus p q) := by
    unfold gcd RootDiff.modulus meet
    rw [deg_eq (c v),hc,← deg_eq]
    exact gcdAux_eq hc _ rfl (hc v)
  change readU (quot c p (gcd c p (c v))) = _
  simp only [quot,removeRoots,quotientU,deg_eq,h]
  split
  · rfl
  exact quotAux_eq hc _ rfl h rfl

end ThreePlane.Compute.Code.Compact
