module

public import ThreeGlobal.ExchangeLRFactorList
public import ThreeGlobal.ExchangeLRSliceGlue

/-! Degree factorization over all partitions in the rectangle, including off-degree inputs. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Slice

open Module ThreePlane.Frame ThreePlane.Duality ThreePlane.Bridge ThreePlane.Exchange
open Diag PairSystem
variable {ι κ : Type} {k n m : ℕ} {F : ι → Mat n n} {a : ι → Fin k → ℕ}

open Product
variable {l r : List (Part k m)}

theorem top_bad (x : Part k m) (h : size x + (l.map size).sum ≠ k*m) :
    top (x :: l) = 0 := by
  rw [top,ite_eq_right (show ((x :: l).map size).sum ≠ k*m from h)]

theorem reduce_sum (l r : List (Part k m)) :
    (∑ x : Part k m, top (dual x :: l) * top (x :: r)) =
    ∑ x : {x : Part k m // size x = (l.map size).sum}, top (dual x.val :: l) * top (x.val :: r) := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x => size x = (l.map size).sum)
    (fun x => top (dual x :: l) * top (x :: r))]
  refine (congrArg (_ + ·) (Finset.sum_eq_zero ?_)).trans (Nat.add_zero _)
  intro x _
  have e := x.property
  have := size_dual_add x.val
  rw [top_bad (dual x.val) (by omega),zero_mul]

theorem factor (k m : ℕ) : Factor k m := by
  intro l r
  rw [reduce_sum]
  by_cases ar : (l.map size).sum + (r.map size).sum = k*m
  · obtain ⟨s,h⟩ := top_append ar
    rw [h,diagonal s]
    refine Fintype.sum_equiv (splitEquiv l) _ _ fun p => ?_
    let x := dual (complement p.property.1)
    have eq : size x = (l.map size).sum := (splitEquiv l p).property
    have d := size_dual_add x
    change _ = top (dual x :: l) * top (x :: r)
    rw [top_plus _ (by omega),top_plus _ (by omega)]
    dsimp only [x]
    rw [dual_dual,complement_dual]
    rfl
  rw [top,List.map_append,List.sum_append,ite_eq_right ar]
  symm
  apply Finset.sum_eq_zero
  intro x _
  have eq := x.property
  rw [top_bad x.val (by omega),mul_zero]

end ThreePlane.Compute.LR.Slice
