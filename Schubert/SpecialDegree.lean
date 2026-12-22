module

public import Schubert.PieriGeometric
public import Schubert.PresentationNumber
public import Schubert.PresentationFinite
public import Schubert.PresentationRectangle

@[expose] public section

/-!
# Schubert products and the geometric degree

The Schubert number, the exact coefficient of the point in the integral
Grassmannian presentation, the number of generic solutions and the
degree of the length-weighted cycle on every transverse intersection
are equal. The presentation is explicit, with its multiplication and
integration proved inside Lean. Its interpretation as the ordinary
cohomology ring is classical, outside the scope of this construction.
-/

noncomputable section
namespace Schubert.Special
open AlgebraicGeometry Global Relative Divisorial Presentation Analytic

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

variable (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)

include hm cap total in
theorem count (K : Type) [Field K] [CharZero K] :
    sheetCount K α β a hk = number (Fintype.card α) (Fintype.card β) a := by
  let e := (Fintype.equivFin ι).symm
  exact (Pieri.geometric_degree K e hk hm cap total).trans (number_eq _ _ _ e).symm

include hm cap total in
theorem intersection_number (K : Type) [Field K] [CharZero K] :
    letI : NeZero (Fintype.card α) := ⟨hk.ne'⟩
    let d := sheetCount K α β a hk
    let P := ∏ i, sigma (Fintype.card α) (Fintype.card β) (a i)
    integrate (Fintype.card α) (Fintype.card β) P = (d : ℤ) ∧
    ∀ z : ℤ, P = z • Presentation.point (Fintype.card α) (Fintype.card β) ↔ z = (d : ℤ) := by
  let : NeZero (Fintype.card α) := ⟨hk.ne'⟩
  rw [count hk hm cap total K]
  exact ⟨degree_formula _ _ a,product_iff _ _ a total⟩

include hk hm cap total in
theorem cycle_integral (B : Locus α β a) :
    letI : NeZero (Fintype.card α) := ⟨hk.ne'⟩
    letI := (Intersection.etale B.val hk cap total B.property).1
    letI := Cycles.finite_source (Intersection.toField B.val)
    let P := ∏ i, sigma (Fintype.card α) (Fintype.card β) (a i)
    integrate (Fintype.card α) (Fintype.card β) P =
      ((AlgebraicCycle.degree (Intersection.toField B.val)
        (Cycles.fundamental (Intersection.toField B.val)) : ℕ) : ℤ) := by
  let : NeZero (Fintype.card α) := ⟨hk.ne'⟩
  let := (Intersection.etale B.val hk cap total B.property).1
  let := Cycles.finite_source (Intersection.toField B.val)
  exact (intersection_number hk hm cap total ℂ).1.trans
    (congrArg (fun n : ℕ => (n : ℤ))
      (Intersection.degree B.val hk hm cap total B.property).symm)

end Schubert.Special
