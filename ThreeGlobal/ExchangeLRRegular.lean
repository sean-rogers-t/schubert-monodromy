module

public import ThreeGlobal.ExchangeLRRegularLinear
import Schubert.PenSimpleGeneric
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-!
# Generic regularity in the quotient chart

At an independent input, field derivations prescribe the image velocity
of each input vector separately. Differentiating a solution gives an
arbitrary change to all incidence equations, with normalization fixed.
This yields rigidity in the square case.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Chart

variable {n q : ℕ} {ι : Type} {d : ι → ℕ} {p : Anchor n ι}
  {x : Data n q d} {u : Point n ι}

private theorem onto_col (a : Normal p u) : Function.Surjective (col u.1) := by
  intro w
  refine ⟨Pi.single (p.1 0) (w 0) + Pi.single (p.1 1) (w 1), ?_⟩
  funext i
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl <;>
    simp [col, mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_ite, a.1, pin]

private theorem onto_det (a : Normal p u) (i : ι) : Function.Surjective (det (u.2 i)) := by
  intro z
  have h := a.2 i
  have hi : p.2 i = 0 ∨ p.2 i = 1 := by omega
  rcases hi with e | e <;> rw [e] at h
  · exact ⟨fun j => if j = 0 then 0 else z, by simp [det,h]⟩
  exact ⟨fun j => if j = 0 then -z else 0, by simp [det,h]⟩

private def rate (D : Derivation ℚ ℂ ℂ) (u : Point n ι) : Point n ι :=
  (fun i => D ∘ u.1 i, fun i => D ∘ u.2 i)

private theorem rate_col (D : Derivation ℚ ℂ ℂ) (u : Point n ι) (z : V n) :
    D ∘ col u.1 z = col (rate D u).1 z + col u.1 (D ∘ z) := by
  funext i
  simp only [Function.comp_apply, col, rate, Pi.add_apply, map_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (z j), add_comm]

private theorem rate_det (D : Derivation ℚ ℂ ℂ) (v w : U) :
    D (det v w) = det (D ∘ v) w + det v (D ∘ w) := by
  simp only [det, Function.comp_apply, map_sub, D.leibniz, smul_eq_mul]
  ring

private theorem det_add_second (v w z : U) : det v (w + z) = det v w + det v z := by
  simp only [det, Pi.add_apply]
  ring

private theorem rate_velocity (a : Normal p u) (b : Solved x u)
    (D : Derivation ℚ ℂ ℂ) (w : Index q d → U)
    (hw : ∀ k, col u.1 (D ∘ x k) = w k) :
    velocityMap p x u (rate D u) =
      (0, 0, fun j => -w (.inl j), fun i j => -det (u.2 i) (w (.inr ⟨i,j⟩))) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext i j
    change D (u.1 (p.1 i) j) = 0
    rw [a.1]
    by_cases e : j = i <;> simp [pin, e]
  · funext i
    change D (u.2 i (p.2 i)) = 0
    rw [a.2, D.map_one_eq_zero]
  · funext j
    have h := rate_col D u (x (.inl j))
    rw [b.1, hw] at h
    apply eq_neg_of_add_eq_zero_left
    exact h.symm.trans (funext fun _ => map_zero D)
  funext i j
  have h := congrArg D (b.2 i j)
  rw [rate_det, rate_col, hw, det_add_second, ← add_assoc, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h

variable [Fintype ι]

private theorem realize (h : Free x) (a : Normal p u) (w : Index q d → U) :
    ∃ D : Derivation ℚ ℂ ℂ, ∀ k, col u.1 (D ∘ x k) = w k := by
  choose y hy using fun k => onto_col a (w k)
  obtain ⟨D,hD⟩ := Schubert.PenSimple.prescribe h (fun k => y k.1 k.2)
  refine ⟨D, fun k => ?_⟩
  have he : D ∘ x k = y k := funext fun j => hD (k,j)
  rw [he,hy]

private theorem fixed_velocity (h : Free x) (a : Normal p u) (b : Solved x u)
    (z : Fin q → U) (t : (i : ι) → Fin (d i + 1) → ℂ) :
    ∃ v, velocityMap p x u v = (0,0,z,t) := by
  choose y hy using fun i j => onto_det a i (-t i j)
  let w : Index q d → U := Sum.elim (fun j => -z j) (fun k => y k.1 k.2)
  obtain ⟨D,hD⟩ := realize h a w
  refine ⟨rate D u, ?_⟩
  rw [rate_velocity a b D w hD]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
  · exact funext fun j => neg_neg (z j)
  funext i j
  change -det (u.2 i) (y i j) = t i j
  rw [hy, neg_neg]

/-- The two normalization blocks can be set first. Field derivations then
give the remaining velocities with zero change in those blocks. -/
theorem Free.velocity_surjective (h : Free x) (a : Normal p u) (b : Solved x u) :
    Function.Surjective (velocityMap p x u) := by
  rintro ⟨A,C,z,t⟩
  let w : Point n ι :=
    (fun k j => u.1 k 0 * A 0 j + u.1 k 1 * A 1 j, fun i _ => C i)
  let y := velocityMap p x u w
  obtain ⟨v,hv⟩ := fixed_velocity h a b (z - y.2.2.1) (t - y.2.2.2)
  refine ⟨v + w, ?_⟩
  rw [map_add, hv]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · change 0 + y.1 = A
    rw [zero_add]
    funext i j
    change u.1 (p.1 i) 0 * A 0 j + u.1 (p.1 i) 1 * A 1 j = A i j
    rw [a.1]
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> simp [pin]
  · exact zero_add C
  · exact sub_add_cancel _ _
  exact sub_add_cancel _ _

/-- Every normalized solution of a square system with independent
input vectors is isolated to first order. -/
theorem Free.rigid (h : Free x) (s : Square n q d) (a : Normal p u) (b : Solved x u) :
    Rigid p x u := by
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank s.finrank_eq).mpr
    (h.velocity_surjective a b)
  exact fun v hv => hi (hv.trans (map_zero _).symm)

/-- Move each cut vector in the direction of its marked line. Rigidity
forces the point to stay fixed, so none of those vectors could have had
zero image in the quotient. -/
theorem Free.nonzero (h : Free x) (s : Square n q d) (a : Normal p u) (b : Solved x u)
    (i : ι) (j : Fin (d i + 1)) : col u.1 (x (.inr ⟨i,j⟩)) ≠ 0 := by
  let w : Index q d → U := Sum.elim (fun _ => 0) (fun k => u.2 k.1)
  obtain ⟨D,hD⟩ := realize h a w
  have hz : rate D u = 0 := by
    apply h.rigid s a b
    rw [← velocityMap_apply, rate_velocity a b D w hD]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
    · exact funext fun _ => neg_zero
    funext l r
    change -det (u.2 l) (u.2 l) = 0
    unfold det
    ring
  intro he
  have hc := rate_col D u (x (.inr ⟨i,j⟩))
  rw [he, hz, hD] at hc
  have hc' := congrFun hc (p.2 i)
  change D 0 = col (0 : Mat n) (x (.inr ⟨i,j⟩)) (p.2 i) + u.2 i (p.2 i) at hc'
  simp [col, a.2] at hc'

end ThreePlane.Compute.LR.Chart
