module

public import Schubert.StaircaseScaling
public import Mathlib.Algebra.Order.Rearrangement

@[expose] public section

noncomputable section
namespace Schubert.Staircase

variable {k m s : ℕ}

open Finset Matrix Equiv Filter Topology

variable {x : Fin (k+1) → Fin s} {y : Fin (k+1) → Fin (k+m)}

def weight (x : Fin (k+1) → Fin s) (y : Fin (k+1) → Fin (k+m))
    (σ : Perm (Fin (k+1))) : ℕ := ∑ j, (x (σ j)).val * (y j).val

theorem minimal (hx : StrictMono x) (hy : StrictAnti y)
    {σ : Perm (Fin (k+1))} (ne : σ ≠ 1) :
    weight x y 1 < weight x y σ := by
  have h : Antivary (fun i => (x i).val) (fun i => (y i).val) :=
    fun _ _ h => hx.monotone (hy.lt_iff_gt.mp h).le
  apply h.sum_mul_lt_sum_comp_perm_mul_iff.mpr
  intro he
  have mon : StrictMono σ := by
    intro i j hij
    have le : x (σ i) ≤ x (σ j) := he (hy hij)
    exact lt_of_le_of_ne (hx.le_iff_le.mp le) (σ.injective.ne hij.ne)
  exact ne (Equiv.ext fun i => congrFun mon.eq_id i)

def minor (x : Fin (k+1) → Fin s) (y : Fin (k+1) → Fin (k+m))
    (p : ℂ × Arr k m s) : ℂ :=
  ∑ σ : Perm (Fin (k+1)), (↑(↑(Perm.sign σ) : ℤ) : ℂ) *
    p.1 ^ (weight x y σ - weight x y 1) * ∏ j, p.2 (x (σ j)) (y j)

theorem minor_start (hx : StrictMono x) (hy : StrictAnti y) (X : Arr k m s) :
    minor x y (0,X) = ∏ j, X (x j) (y j) := by
  unfold minor
  rw [sum_eq_single_of_mem 1 (mem_univ _)]
  · simp
  · intro σ _ ne
    simp [zero_pow (Nat.sub_pos_of_lt (minimal hx hy ne)).ne']

theorem smooth_minor : ContDiff ℂ 1 (minor x y) := by
  apply ContDiff.sum
  intro σ _
  apply ContDiff.mul (contDiff_const.mul (contDiff_fst.pow _))
  apply contDiff_prod
  intro j _
  exact (contDiff_apply ℂ _ (y j)).comp ((contDiff_apply ℂ _ (x (σ j))).comp contDiff_snd)

theorem det_low {t : ℂ} {X : Arr k m s} (lo : Low t X) :
    (Matrix.of fun i j => sX t X (x i) (y j)).det = 0 := by
  let U := Submodule.span ℂ (Set.range (sX t X))
  let v : Fin (k+1) → U := fun i => ⟨sX t X (x i),Submodule.subset_span (Set.mem_range_self _)⟩
  let f : U →ₗ[ℂ] (Fin (k+1) → ℂ) := (LinearMap.pi fun j =>
    (LinearMap.proj (y j)).comp U.subtype)
  apply Matrix.det_eq_zero_of_not_linearIndependent_rows
  intro h
  have li : LinearIndependent ℂ v := LinearIndependent.of_comp f h
  have eq := li.fintype_card_le_finrank.trans lo
  rw [Fintype.card_fin] at eq
  exact Nat.not_succ_le_self _ eq

theorem minor_zero (hx : StrictMono x) (hy : StrictAnti y)
    {t : ℂ} {X : Arr k m s} (nt : t ≠ 0) (lo : Low t X) : minor x y (t,X) = 0 := by
  apply mul_left_cancel₀ (pow_ne_zero (weight x y 1) nt)
  rw [mul_zero]
  rw [← det_low (x:=x) (y:=y) lo,Matrix.det_apply', minor, Finset.mul_sum]
  apply sum_congr rfl
  intro σ _
  have w : weight x y 1 ≤ weight x y σ := by
    by_cases h : σ = 1
    · rw [h]
    · exact (minimal hx hy h).le
  simp only [Matrix.of_apply,sX,prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  have pow : t ^ (∑ i, (x (σ i)).val * (y i).val) =
      t ^ weight x y 1 * t ^ (weight x y σ - weight x y 1) := by
    rw [← pow_add,Nat.add_sub_of_le w]
    rfl
  rw [pow]
  ring

end Schubert.Staircase
