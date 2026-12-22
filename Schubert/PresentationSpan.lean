module

public import Schubert.PresentationGenerator
public import Schubert.PresentationShape

@[expose] public section

/-! # Integral generation by Jacobi–Trudi classes in the rectangle

The span contains the unit. The alternant Pieri formula and high-column
vanishing show it is stable under multiplying by complete homogeneous
classes. Since those generate the entire symmetric polynomial ring, this
gives integral spanning without rationalization or a rank argument.
-/

noncomputable section
namespace Schubert.Presentation
open Alternant

variable {k m : ℕ}

/-- All untruncated Schur classes map into the rectangle span. -/
theorem schur_mem {x : Fin k → ℕ} (hx : Antitone x) :
    mk k m (schur (weight x)) ∈ Submodule.span ℤ (Set.range (basisClass k m)) := by
  by_cases h : ∀ i, x i ≤ m
  · exact Submodule.subset_span ⟨⟨x,hx,h⟩,rfl⟩
  · obtain ⟨j,hj⟩ := not_forall.mp h
    rw [out_of_bounds j (lt_of_not_ge hj) hx]
    exact Submodule.zero_mem _

theorem one_mem_span :
    (1 : Gr k m) ∈ Submodule.span ℤ (Set.range (basisClass k m)) := by
  have h := schur_mem (m := m) (x := (0 : Fin k → ℕ)) antitone_const
  rwa [schur_zero,map_one] at h

theorem span_mul_sigma {p : Gr k m}
    (hp : p ∈ Submodule.span ℤ (Set.range (basisClass k m))) (t : ℕ) :
    p * sigma k m t ∈ Submodule.span ℤ (Set.range (basisClass k m)) := by
  let S := Submodule.span ℤ (Set.range (basisClass k m))
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨x,rfl⟩ := h
    rw [basisClass,product_rule x.property.1]
    exact S.sum_mem fun d _ => schur_mem d.property.anti
  | zero =>
    rw [zero_mul]
    exact S.zero_mem
  | add p q _ _ hp hq =>
    rw [add_mul]
    exact S.add_mem hp hq
  | smul a p _ hp =>
    rw [smul_mul_assoc]
    exact S.smul_mem a hp

/-- A subring of multipliers, formed before passing to the quotient. -/
def multipliers (S : Submodule ℤ (Gr k m)) : Subring (Sym k) where
  carrier := {q | ∀ p ∈ S, p * mk k m q ∈ S}
  zero_mem' := by
    intro p _
    rw [map_zero,mul_zero]
    exact S.zero_mem
  one_mem' := by
    intro p hp
    rwa [map_one,mul_one]
  add_mem' := by
    intro x y hx hy p hp
    rw [map_add,mul_add]
    exact S.add_mem (hx p hp) (hy p hp)
  neg_mem' := by
    intro x hx p hp
    rw [map_neg]
    exact (mul_neg p (mk k m x)).symm ▸ S.neg_mem (hx p hp)
  mul_mem' := by
    intro x y hx hy p hp
    rw [map_mul,← mul_assoc]
    exact hy _ (hx p hp)

/-- The integral span of the in-bounds Schur determinants is the entire
quotient, including the zero-height and zero-width rectangles. -/
theorem span_basisClass (k m : ℕ) :
    Submodule.span ℤ (Set.range (basisClass k m)) = ⊤ := by
  let S := Submodule.span ℤ (Set.range (basisClass k m))
  have hmul : multipliers S = ⊤ :=
    complete_generate _ fun t _ p hp => span_mul_sigma hp t
  apply top_unique
  intro p _
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective p
  have hq : q ∈ multipliers S := by rw [hmul]; exact Subring.mem_top _
  have h := hq 1 one_mem_span
  rwa [one_mul] at h

end Schubert.Presentation
