module

public import Schubert.PresentationComplement

@[expose] public section

/-! # Self-adjointness of multiplication under the complement pairing

First pair the integral basis formally by complementary shapes, without
using the integral map. Every special class is self-adjoint for this
pairing by the transposed Pieri rule. Stability under sums, negation and
products then handles the entire symmetric polynomial quotient.
-/

noncomputable section
namespace Schubert.Presentation
open Alternant Finset

variable {k m : ℕ} [NeZero k]

local instance (k m : ℕ) : Fintype (Shape k m) := Fintype.ofFinite _

/-- The integral pairing obtained by taking complementary coordinates. -/
def pairing (p q : Gr k m) : ℤ :=
  ∑ x : Shape k m, atShape x p * atShape (dualShape x) q

theorem pairing_left (x : Shape k m) (q : Gr k m) :
    pairing (basisClass k m x) q = atShape (dualShape x) q := by
  classical
  simp [pairing,atShape_basis]

theorem pairing_right (p : Gr k m) (y : Shape k m) :
    pairing p (basisClass k m y) = atShape (dualShape y) p := by
  classical
  simp [pairing,atShape_basis,dualShape_eq]

theorem pairing_add_left (p q r : Gr k m) :
    pairing (p+q) r = pairing p r + pairing q r := by
  simp only [pairing,map_add,add_mul,sum_add_distrib]

theorem pairing_add_right (p q r : Gr k m) :
    pairing p (q+r) = pairing p q + pairing p r := by
  simp only [pairing,map_add,mul_add,sum_add_distrib]

theorem pairing_smul_left (c : ℤ) (p q : Gr k m) :
    pairing (c • p) q = c • pairing p q := by
  simp only [pairing,map_zsmul,smul_sum,smul_mul_assoc]

theorem pairing_smul_right (c : ℤ) (p q : Gr k m) :
    pairing p (c • q) = c • pairing p q := by
  simp only [pairing,map_zsmul,smul_sum,mul_smul_comm]

/-- The single-class identity extended from basis vectors in both slots. -/
theorem pairing_sigma (p q : Gr k m) (t : ℕ) :
    pairing (p * sigma k m t) q = pairing p (q * sigma k m t) := by
  have hp : p ∈ Submodule.span ℤ (Set.range (basisClass k m)) := by
    rw [span_basisClass]; exact Submodule.mem_top
  have hq : q ∈ Submodule.span ℤ (Set.range (basisClass k m)) := by
    rw [span_basisClass]; exact Submodule.mem_top
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨x,rfl⟩ := hp
    induction hq using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨y,rfl⟩ := hq
      rw [pairing_left,pairing_right,transpose_sigma x y]
    | zero => simp [pairing]
    | add p q _ _ a b => rw [add_mul,pairing_add_right,pairing_add_right,a,b]
    | smul c p _ h => rw [smul_mul_assoc,pairing_smul_right,pairing_smul_right,h]
  | zero => simp [pairing]
  | add p q _ _ a b => rw [add_mul,pairing_add_left,pairing_add_left,a,b]
  | smul c p _ h => rw [smul_mul_assoc,pairing_smul_left,pairing_smul_left,h]

def adjoint (k m : ℕ) [NeZero k] : Subring (Sym k) where
  carrier := {f | ∀ p q : Gr k m, pairing (p * mk k m f) q = pairing p (q * mk k m f)}
  zero_mem' := by intro p q; simp [pairing]
  one_mem' := by intro p q; simp
  add_mem' := by
    intro x y hx hy p q
    rw [map_add,mul_add,mul_add,pairing_add_left,pairing_add_right,hx p q,hy p q]
  neg_mem' := by
    intro x hx p q
    have ne (p : Gr k m) : p * mk k m (-x) = (-1 : ℤ) • (p * mk k m x) := by
      rw [map_neg,neg_one_zsmul]
      exact mul_neg p (mk k m x)
    rw [ne,ne,pairing_smul_left,pairing_smul_right,hx p q]
  mul_mem' := by
    intro x y hx hy p q
    rw [map_mul,← mul_assoc,hy _ _,hx _ _,mul_right_comm q,mul_assoc]

theorem pairing_shift (p q r : Gr k m) : pairing (p*r) q = pairing p (q*r) := by
  have h : adjoint k m = ⊤ := complete_generate _ fun t _ p q => pairing_sigma p q t
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective r
  have hf : f ∈ adjoint k m := by rw [h]; exact Subring.mem_top _
  exact hf p q

end Schubert.Presentation
