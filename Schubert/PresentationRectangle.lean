module

public import Schubert.PresentationBasic
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

/-!
# The rectangle and the top special class

The Jacobi–Trudi matrix for the rectangle is upper triangular after
imposing the quotient rank. Each diagonal term is the top special class.
-/

noncomputable section
namespace Schubert.Presentation
open Finset Alternant

theorem upper_image_det {R S : Type} [CommRing R] [CommRing S]
    {k : ℕ} (f : R →+* S) (T : Matrix (Fin k) (Fin k) R) (v : S)
    (upper : ∀ i j, j < i → f (T i j) = 0) (diag : ∀ i, f (T i i) = v) :
    f T.det = v ^ k := by
  have ht : (f.mapMatrix T).IsUpperTriangular := upper
  rw [RingHom.map_det,Matrix.det_of_isUpperTriangular ht]
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,diag,prod_const,card_univ,Fintype.card_fin]

theorem point_pow (k m : ℕ) : point k m = sigma k m m ^ k := by
  refine upper_image_det (R:=Sym k) (S:=Gr k m) (mk k m)
    (Matrix.of fun i j : Fin k => entries k (rect k m j) (k-1-i.val)) (sigma k m m) ?_ ?_
  · intro i j h
    have lt : j.val < i.val := h
    have hi := i.isLt
    have hj := j.isLt
    have le : k-1-i.val ≤ rect k m j := by simp only [rect,weight];omega
    have high : m < rect k m j - (k-1-i.val) := by simp only [rect,weight];omega
    rw [Matrix.of_apply,entries,ite_eq_left le]
    exact sigma_high high
  · intro i
    have le : k-1-i.val ≤ rect k m i := by simp only [rect,weight];omega
    have eq : rect k m i - (k-1-i.val) = m := Nat.add_sub_cancel _ _
    rw [Matrix.of_apply,entries,ite_eq_left le,eq]
    rfl

end Schubert.Presentation
