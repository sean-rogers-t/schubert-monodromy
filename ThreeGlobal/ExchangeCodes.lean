module

public import ThreeGlobal.ExchangeFractions
public import ThreeGlobal.ExchangeTerms
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.CharP.Algebra

/-! Interpreting term codes over the parameter field, in any number
of variables or in the one primitive-element variable. -/

@[expose] public section
namespace ThreePlane.Compute

open MvPolynomial
variable {A R σ T : Type} [CommRing R]

def Term.run (o : Ops A) (x : T → A) (y : σ → A) : Term T σ → A
  | .lit z => o.num z
  | .par i => x i
  | .var i => y i
  | .plus p q => o.add (p.run o x y) (q.run o x y)
  | .times p q => o.mul (p.run o x y) (q.run o x y)

theorem Term.run_eval {o : Ops A} {v : A → R} (M : Models o v)
    (x : T → A) (y : σ → A) (p : Term T σ) :
    v (p.run o x y) = p.eval (v ∘ x) (v ∘ y) := by
  induction p <;> simp only [run, eval, M.num, M.add, M.mul, Function.comp_apply, *]

namespace Code
variable [DecidableEq T]

/-- Generic parameters inside the purely transcendental field. -/
noncomputable def params (i : T) : Base T :=
  algebraMap (MvPolynomial T ℤ) _ (X i)

noncomputable def poly (p : Term T σ) : MvPolynomial σ (Base T) :=
  p.eval (C ∘ params) X

omit [DecidableEq T] in
theorem map_poly [Algebra (Base T) R] (y : σ → R) (p : Term T σ) :
    aeval y (poly p) = p.eval (algebraMap (Base T) R ∘ params) y := by
  induction p <;> simp [poly, Term.eval, *] at *

abbrev Multi (T σ : Type) := Raw σ (RF T)
abbrev Uni (T : Type) := Multi T Unit

def multi [DecidableEq σ] (p : Term T σ) : Multi T σ :=
  p.run (Raw.ops (RF.ops T) σ) (fun i => Raw.con (RF.param i)) (Raw.var (RF.ops T))

noncomputable def readM : Multi T σ → MvPolynomial σ (Base T) := Raw.read RF.read
noncomputable def readU (a : Uni T) : Polynomial (Base T) :=
  uniqueAlgEquiv (Base T) Unit (readM a)

theorem modelM [DecidableEq σ] : Models (Raw.ops (RF.ops T) σ) readM :=
  Raw.model RF.model

theorem modelU : Models (Raw.ops (RF.ops T) Unit) (readU (T := T)) := by
  refine ⟨(uniqueAlgEquiv (Base T) Unit).surjective.comp modelM.onto,
    fun z => ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
  · rw [readU, modelM.num, map_intCast]
  · rw [readU, modelM.add, map_add]; rfl
  · rw [readU, modelM.mul, map_mul]; rfl
  · rw [modelM.eq, readU, readU, (uniqueAlgEquiv (Base T) Unit).injective.eq_iff]

theorem read_multi [DecidableEq σ] (p : Term T σ) : readM (multi p) = poly p := by
  rw [multi, Term.run_eval modelM]
  have h : (readM ∘ (fun i : T => Raw.con (σ := σ) (RF.param i))) = C ∘ params := by
    funext i
    simp only [Function.comp_apply, readM, Raw.read_con, RF.read_param, params]
  have g : (readM ∘ Raw.var (RF.ops T) (σ := σ)) = X := funext (Raw.read_var RF.model)
  rw [h, g]; rfl

def uni (y : σ → Uni T) (p : Term T σ) : Uni T :=
  p.run (Raw.ops (RF.ops T) Unit) (fun i => Raw.con (RF.param i)) y

theorem read_uni (y : σ → Uni T) (p : Term T σ) :
    readU (uni y p) = aeval (readU ∘ y) (poly p) := by
  rw [uni, Term.run_eval modelU, map_poly]
  have h : (readU ∘ (fun i : T => Raw.con (σ := Unit) (RF.param i))) =
      algebraMap (Base T) (Polynomial (Base T)) ∘ params := by
    funext i
    simp only [Function.comp_apply, readU, readM, Raw.read_con, RF.read_param,
      uniqueAlgEquiv_apply, eval₂_C, params, Polynomial.algebraMap_eq]
  rw [h]

def nonconstant (h : Uni T) : Bool :=
  !(Raw.ops (RF.ops T) Unit).eq h (Raw.con (Raw.collect (RF.ops T) [] h))

theorem nonconstant_iff (h : Uni T) :
    nonconstant h = true ↔ 0 < (readU h).natDegree := by
  have c : readU (Raw.con (Raw.collect (RF.ops T) [] h)) =
      Polynomial.C ((readU h).coeff 0) := by
    simp only [readU, readM, Raw.read_con, Raw.read_collect RF.model,
      coeff_uniqueAlgEquiv, Finsupp.single_zero, Raw.expo]
    rw [uniqueAlgEquiv_apply, eval₂_C]
  rw [nonconstant, Bool.not_eq_true', ← Bool.not_eq_true, modelU.eq, c,
    Nat.pos_iff_ne_zero]
  exact not_congr ⟨fun e => Polynomial.natDegree_eq_zero.mpr ⟨_, e.symm⟩,
    Polynomial.eq_C_of_natDegree_eq_zero⟩

end Code
end ThreePlane.Compute
