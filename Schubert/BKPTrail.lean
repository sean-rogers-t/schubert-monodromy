module

public import Schubert.BKPCore
public import Schubert.BKPProduct

@[expose] public section

/-!
# Horizontal-strip matrices count Pieri trails

Cut a trail at its first intermediate partition. Monotonicity bounds
that partition by the final one, so the matrix product over the rectangle
counts all trails, even when some strip sizes are zero or exceed the width.
-/

noncomputable section
namespace Schubert.KP
open Presentation Alternant
open scoped Classical

variable {k m s : ℕ} {x y : Shape k m}

section Split
variable {b : Fin (s+1) → ℕ}

private def firstShape (p : Trail x.val y.val b) : {z : Shape k m // Step (b 0) x z} := by
  refine ⟨⟨p.width (Fin.succ 0),p.anti x.property.1 _,
    fun j => (p.bound _ j).trans (y.property.2 j)⟩,?_,?_,?_⟩
  · simpa only [Fin.castSucc_zero,p.start] using p.step 0
  · simpa only [Fin.castSucc_zero,p.start] using p.interlace 0
  · simpa only [Fin.castSucc_zero,p.start] using p.size 0

private def rest (p : Trail x.val y.val b) :
    Trail (firstShape p).val.val y.val (fun i : Fin s => b i.succ) where
  width i := p.width i.succ
  start := rfl
  finish := p.finish
  step i := p.step i.succ
  interlace i := p.interlace i.succ
  size i := p.size i.succ

private def joinStep (z : {z : Shape k m // Step (b 0) x z})
    (q : Trail z.val.val y.val (fun i : Fin s => b i.succ)) : Trail x.val y.val b where
  width := Fin.cons x.val q.width
  start := Fin.cons_zero _ _
  finish := by rw [← Fin.succ_last,Fin.cons_succ,q.finish]
  step := by
    intro i
    cases i using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ,q.start]
      exact z.property.1
    | succ i =>
      rw [Fin.castSucc_succ,Fin.cons_succ,Fin.cons_succ]
      exact q.step i
  interlace := by
    intro i
    cases i using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ,q.start]
      exact z.property.2.1
    | succ i =>
      rw [Fin.castSucc_succ,Fin.cons_succ,Fin.cons_succ]
      exact q.interlace i
  size := by
    intro i
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ,q.start]
      exact z.property.2.2
    | succ i =>
      simp only [Fin.castSucc_succ,Fin.cons_succ]
      exact q.size i

/-- Splitting at the first partition stays inside the same rectangle. -/
private def splitTrail :
    Trail x.val y.val b ≃ Σ z : {z : Shape k m // Step (b 0) x z},
      Trail z.val.val y.val (fun i : Fin s => b i.succ) where
  toFun p := ⟨firstShape p,rest p⟩
  invFun q := joinStep q.1 q.2
  left_inv p := by
    apply Trail.ext
    funext i
    cases i using Fin.cases with
    | zero => exact p.start.symm
    | succ i => simp only [joinStep,rest,Fin.cons_succ]
  right_inv := by
    rintro ⟨z,q⟩
    have e : (firstShape (joinStep (b:=b) z q)).val.val = z.val.val := by
      change (Fin.cons (α:=fun _ => Fin k → ℕ) x.val q.width) (Fin.succ 0) = z.val.val
      rw [Fin.cons_succ,q.start]
    apply Sigma.ext (Subtype.ext (Subtype.ext e))
    apply Trail.hext e
    funext i
    simp only [rest,joinStep,Fin.cons_succ]

end Split

theorem product_trail (b : Fin s → ℕ) (x y : Shape k m) :
    product b x y = (Nat.card (Trail x.val y.val b) : ℤ) := by
  induction s generalizing x with
  | zero =>
    rw [product_zero, Matrix.one_apply, Trail.card_empty]
    by_cases h : x = y
    · simp [h]
    have ne : y.val ≠ x.val := fun e => h (Subtype.ext e.symm)
    simp [h,ne]
  | succ s ih =>
    rw [product_succ,Matrix.mul_apply,Nat.card_congr splitTrail,Nat.card_sigma,
      Nat.cast_sum,← Fintype.sum_subtype_add_sum_subtype (Step (b 0) x)]
    have h : (∑ z : {z : Shape k m // ¬ Step (b 0) x z},
        H (b 0) x z.val * product (fun i : Fin s => b i.succ) z.val y) = 0 := by
      exact Finset.sum_eq_zero (fun z _ => by simp [H,z.property])
    rw [h,add_zero]
    apply Finset.sum_congr rfl
    intro z _
    simp [H,z.property,ih]

/-- The empty-to-rectangle entry is the integral special Schubert number. -/
theorem product_number (k m : ℕ) {s : ℕ} (b : Fin s → ℕ) :
    product b (empty k m) (rect k m) = (Presentation.number k m b : ℤ) := by
  rw [product_trail,← BEval.number_eq,BEval.number,BEval.trails_eq]
  rfl


scoped instance trailFintype {u v : Fin k → ℕ} {b : Fin s → ℕ} : Fintype (Trail u v b) :=
  Fintype.ofFinite _

/-- The number of rows occupied by the distinguished strip, minus one. -/
def rowWeight {b : Fin s → ℕ} {u v : Fin k → ℕ} (j : Fin s) (T : Trail u v b) : ℤ :=
  ((Finset.univ.filter (fun l => T.width j.castSucc l < T.width j.succ l)).card : ℤ) - 1

def weighted (b : Fin s → ℕ) (j : Fin s) : Mat k m :=
  Matrix.of fun x y => ∑ T : Trail x.val y.val b, rowWeight j T

theorem weighted_first (b : Fin (s+1) → ℕ) (hp : b 0 = p+1) :
    (weighted b 0 : Mat k m) = E p * product (fun i : Fin s => b i.succ) := by
  ext x y
  rw [weighted,Matrix.of_apply,← Equiv.sum_comp (splitTrail (x:=x) (y:=y) (b:=b)).symm,
    Fintype.sum_sigma,Matrix.mul_apply,← Fintype.sum_subtype_add_sum_subtype (Step (b 0) x)]
  rw [Finset.sum_eq_zero (s:=Finset.univ (α:={z : Shape k m // ¬ Step (b 0) x z}))
    (fun z _ => by simp [E,← hp,z.property]), add_zero]
  apply Finset.sum_congr rfl
  intro z _
  have hw (t : Trail z.val.val y.val (fun i : Fin s => b i.succ)) :
      rowWeight 0 (joinStep (b:=b) z t) = ((rows x z.val).card : ℤ)-1 := by
    simp only [rowWeight,joinStep,Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ,t.start,rows]
  simp only [splitTrail,Equiv.coe_fn_symm_mk,hw,Finset.sum_const,Finset.card_univ,
    product_trail,Nat.card_eq_fintype_card,E,Matrix.of_apply,← hp,z.property,ite_true,nsmul_eq_mul]
  ring

theorem weighted_later (b : Fin (s+1) → ℕ) (j : Fin s) :
    (weighted b j.succ : Mat k m) = H (b 0) * weighted (fun i : Fin s => b i.succ) j := by
  ext x y
  rw [weighted,Matrix.of_apply,← Equiv.sum_comp (splitTrail (x:=x) (y:=y) (b:=b)).symm,
    Fintype.sum_sigma,Matrix.mul_apply,← Fintype.sum_subtype_add_sum_subtype (Step (b 0) x)]
  rw [Finset.sum_eq_zero (s:=Finset.univ (α:={z : Shape k m // ¬ Step (b 0) x z}))
    (fun z _ => by simp [H,z.property]), add_zero]
  apply Finset.sum_congr rfl
  intro z _
  simp only [H,Matrix.of_apply,z.property,ite_true,one_mul,weighted]
  apply Finset.sum_congr rfl
  intro t _
  simp only [splitTrail,Equiv.coe_fn_symm_mk,joinStep,rowWeight,Fin.castSucc_succ,Fin.cons_succ]

theorem rowWeight_nonneg {b : Fin s → ℕ} {u v : Fin k → ℕ}
    (j : Fin s) (hj : 0 < b j) (T : Trail u v b) : 0 ≤ rowWeight j T := by
  have h : ∃ l, T.width j.castSucc l < T.width j.succ l := by
    by_contra! hn
    have a := T.size j
    have e := Finset.sum_le_sum (s:=Finset.univ) (fun l _ => hn l)
    omega
  obtain ⟨l,hl⟩ := h
  have t : 0 < (Finset.univ.filter (fun i => T.width j.castSucc i < T.width j.succ i)).card :=
    Finset.card_pos.mpr ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩⟩
  unfold rowWeight
  omega

end Schubert.KP
