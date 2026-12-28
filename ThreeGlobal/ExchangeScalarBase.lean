module

public import ThreeGlobal.ExchangeEliminateProject
public import Mathlib.Data.Set.Finite.Basic

/-!
# Finite loci under algebraically closed extensions

Eliminating every variable gives an existence test preserved and reflected
by the field inclusion. For a finite locus, add the coordinates of its
points as parameters and require a solution distinct from each of them.
The resulting test fails over the base and therefore over the extension.
-/

@[expose] public section
namespace ThreePlane.Compute.Scalar

open Encodable QF

variable {T σ E L : Type} [Field E] [Field L]

theorem holds_hom (f : E →+* L) (x : T → E) (y : σ → E) (p : QF T σ) :
    Holds (f ∘ x) (f ∘ y) p ↔ Holds x y p := by
  have ev (a : Term T σ) :
      Term.eval (f ∘ x) (f ∘ y) a = f (Term.eval x y a) := by
    induction a <;> simp [Term.eval, *]
  have zero (a : E) : f a = 0 ↔ a = 0 := by
    rw [← f.map_zero, f.injective.eq_iff]
  induction p <;> simp only [Holds, ne_eq, *]

private def nameTerm (x : T → E) : Term T σ → Term E σ
  | .lit n => .lit n
  | .par t => .par (x t)
  | .var i => .var i
  | .plus a b => .plus (nameTerm x a) (nameTerm x b)
  | .times a b => .times (nameTerm x a) (nameTerm x b)

private def nameParams (x : T → E) : QF T σ → QF E σ
  | .truth => .truth
  | .falsity => .falsity
  | .eq0 a => .eq0 (nameTerm x a)
  | .ne0 a => .ne0 (nameTerm x a)
  | .and p q => .and (nameParams x p) (nameParams x q)
  | .or p q => .or (nameParams x p) (nameParams x q)

omit [Field E] in
private theorem nameParams_iff (g : E → L) (x : T → E) (y : σ → L) (p : QF T σ) :
    Holds g y (nameParams x p) ↔ Holds (g ∘ x) y p := by
  have ev (a : Term T σ) :
      Term.eval g y (nameTerm x a) = Term.eval (g ∘ x) y a := by
    induction a <;> simp [nameTerm, Term.eval, *]
  induction p <;> simp only [nameParams, Holds, *]

variable [Fintype σ] [Encodable σ]

private def excludePoints (s : List (σ → E)) : QF E σ :=
  .all s fun z => .any (sortedUniv σ) fun i => .ne0 (Term.par (z i) - .var i)

omit [Field E] in
private theorem excludePoints_iff (g : E → L) (y : σ → L) (s : List (σ → E)) :
    Holds g y (excludePoints s) ↔ ∀ z ∈ s, g ∘ z ≠ y := by
  simp only [excludePoints, holds_all, holds_any, mem_sortedUniv, true_and,
    Holds, Term.eval_sub, Term.eval_par, Term.eval_var, sub_ne_zero, ne_eq,
    funext_iff, Function.comp_apply, not_forall]

variable [DecidableEq σ] [CharZero E] [CharZero L] [IsAlgClosed E] [IsAlgClosed L]

theorem exists_hom_iff (f : E →+* L) (x : T → E) (p : QF T σ) :
    (∃ y, Holds (f ∘ x) y p) ↔ ∃ y, Holds x y p := by
  simpa [Eliminate.reduce_iff, mem_sortedUniv] using
    holds_hom f x (fun _ => 0) (Eliminate.reduce (sortedUniv σ) p)

theorem stable (L : Type) [Field L] [CharZero L] [IsAlgClosed L] [Algebra E L]
    (x : T → E) (p : QF T σ) (fin : {y | Holds x y p}.Finite) :
    {y | Holds (algebraMap E L ∘ x) y p} =
      (fun y => algebraMap E L ∘ y) '' {y | Holds x y p} := by
  classical
  let f := algebraMap E L
  let s := fin.toFinset.toList
  have mem (y : σ → E) : y ∈ s ↔ Holds x y p := by simp [s]
  ext y
  constructor
  · intro hy
    by_contra outside
    let q := (nameParams x p).and (excludePoints s)
    have witness : Holds (f ∘ id) y q := by
      simp only [q,Function.comp_id,Holds,nameParams_iff,excludePoints_iff]
      exact ⟨hy,fun z hz eq => outside ⟨z,(mem z).mp hz,eq⟩⟩
    obtain ⟨z,hz⟩ := (exists_hom_iff f id q).mp ⟨y,witness⟩
    simp only [q,Holds,nameParams_iff,excludePoints_iff,Function.id_comp] at hz
    exact hz.2 z ((mem z).mpr hz.1) rfl
  rintro ⟨z,hz,rfl⟩
  exact (holds_hom f x z p).mpr hz

end ThreePlane.Compute.Scalar
