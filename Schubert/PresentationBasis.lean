module

public import Schubert.PresentationDual
public import Schubert.PresentationSpan
public import Schubert.PresentationNumber

@[expose] public section

/-! # The integral Schur basis and its top coordinate -/

noncomputable section
namespace Schubert.Presentation
open MvPolynomial Finset Alternant

variable {k m s : ℕ}


variable [NeZero k]

/-- Basis indexed by the Young diagrams inside the rectangle. -/
def schubertBasis (k m : ℕ) [NeZero k] : Module.Basis (Shape k m) ℤ (Gr k m) :=
  Module.Basis.mk independent (span_basisClass k m).ge

theorem basis_apply (x : Shape k m) :
    schubertBasis k m x = mk k m (schur (weight x.val)) := by
  rw [schubertBasis,Module.Basis.mk_apply]
  rfl

theorem coordinate (p : Gr k m) (y : Shape k m) :
    (schubertBasis k m).repr p y = atShape y p := by
  classical
  let := Fintype.ofFinite (Shape k m)
  let b := schubertBasis k m
  have h := (b.sum_repr p)
  have a := congrArg (atShape y) h
  rw [map_sum] at a
  rw [← a]
  have be (i : Shape k m) : b i = basisClass k m i := basis_apply i
  simp only [map_zsmul,be,atShape_basis]
  simp [b]

theorem top_coordinate (p : Gr k m) :
    (schubertBasis k m).repr p (rectangle k m) = integrate k m p := by
  rw [coordinate,integrate_eq]

theorem integral_unique (f : Gr k m →+ ℤ)
    (on_basis : ∀ x, f (basisClass k m x) = if rectangle k m = x then 1 else 0) :
    f = integrate k m := by
  classical
  let := Fintype.ofFinite (Shape k m)
  rw [integrate_eq]
  apply AddMonoidHom.ext
  intro p
  rw [← (schubertBasis k m).sum_repr p,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq : schubertBasis k m i = basisClass k m i := basis_apply i
  rw [eq,map_zsmul,map_zsmul,on_basis,atShape_basis]

end Schubert.Presentation
