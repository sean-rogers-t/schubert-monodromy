module

public import ThreeGlobal.ExchangeLRRegularLinear
public import ThreeGlobal.ExchangeLRBranchInverse
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Local continuation on the marked quotient chart

The four blocks of the chart map record the two sets of normalizations,
the common columns, and the determinants at the labels. Its derivative
along every line of unknowns is the specified velocity.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Chart

open scoped Topology

variable {ι : Type} {n q : ℕ} {d : ι → ℕ} {x : Data n q d}
    {p : Anchor n ι} {u : Point n ι}

private def equations (p : Anchor n ι) (z : Data n q d × Point n ι) : Target q d :=
  (fun i => z.2.1 (p.1 i),fun i => z.2.2 i (p.2 i),fun j => col z.2.1 (z.1 (.inl j)),
    fun i j => det (z.2.2 i) (col z.2.1 (z.1 (.inr ⟨i,j⟩))))

private def value (q : ℕ) (d : ι → ℕ) : Target q d := (pin,fun _ => 1,0,0)

private theorem equations_iff (p : Anchor n ι) (z : Data n q d × Point n ι) :
    equations p z = value q d ↔ Normal p z.2 ∧ Solved z.1 z.2 := by
  simp only [equations,value,Prod.mk.injEq,Normal,Solved,funext_iff,Pi.zero_apply,and_assoc]

private theorem col_deriv (M N : Mat n) (w : V n) :
    HasDerivAt (fun t : ℂ => col (M + t • N) w) (col N w) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  exact HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun j (t : ℂ) => (M j i + t • N j i) * w j) (A' := fun j => N j i * w j)
    (fun j _ => (line_deriv (M j i) (N j i)).mul_const (w j))

private theorem det_deriv (M N : Mat n) (w : V n) (a b : U) :
    HasDerivAt (fun t : ℂ => det (a + t • b) (col (M + t • N) w))
      (det b (col M w) + det a (col N w)) 0 := by
  have f := hasDerivAt_pi.mp (line_deriv a b)
  have g := hasDerivAt_pi.mp (col_deriv M N w)
  refine (((f 0).mul (g 1)).sub ((f 1).mul (g 0))).congr_deriv ?_
  simp only [zero_smul,add_zero,det]
  ring

variable [Fintype ι]

private theorem smooth_equations (p : Anchor n ι) :
    ContDiff ℂ 1 (equations (q := q) (d := d) p) := by
  unfold equations col det
  fun_prop

private theorem along (p : Anchor n ι) (x : Data n q d) (u v : Point n ι) :
    HasDerivAt (fun t : ℂ => equations p (x,u + t • v)) (Velocity p x u v) 0 := by
  unfold equations Velocity
  refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ ?_))
  · exact hasDerivAt_pi.mpr fun i => line_deriv (u.1 (p.1 i)) (v.1 (p.1 i))
  · exact hasDerivAt_pi.mpr fun i => line_deriv (u.2 i (p.2 i)) (v.2 i (p.2 i))
  · exact hasDerivAt_pi.mpr fun j => col_deriv u.1 v.1 (x (.inl j))
  exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
    det_deriv u.1 v.1 (x (.inr ⟨i,j⟩)) (u.2 i) (v.2 i)

/-- Near a rigid normalized solution, every parameter has one nearby
normalized solution and the resulting branch is continuous at the base. -/
theorem branch (sq : Square n q d) (a : Normal p u) (b : Solved x u) (h : Rigid p x u) :
    ∃ f : Data n q d → Point n ι, f x = u ∧ ContinuousAt f x ∧
      (∀ᶠ y in 𝓝 x, Normal p (f y) ∧ Solved y (f y)) ∧
      ∀ᶠ z in 𝓝 (x,u), Normal p z.2 → Solved z.1 z.2 → z.2 = f z.1 := by
  obtain ⟨f,hf,c,sol,uniq⟩ := inverse_branch sq.finrank_eq (smooth_equations p)
    (along p x u) h ((equations_iff p (x,u)).mpr ⟨a,b⟩)
  refine ⟨f,hf,c,?_,?_⟩
  · filter_upwards [sol] with y hy
    exact (equations_iff p (y,f y)).mp hy
  filter_upwards [uniq] with z hz ha hb
  exact hz ((equations_iff p z).mpr ⟨ha,hb⟩)

theorem closed_equations (p : Anchor n ι) :
    IsClosed {z : Data n q d × Point n ι | Normal p z.2 ∧ Solved z.1 z.2} := by
  simp only [← equations_iff]
  exact isClosed_eq (smooth_equations p).continuous continuous_const

end ThreePlane.Compute.LR.Chart
