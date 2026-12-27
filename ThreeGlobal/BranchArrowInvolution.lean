module

public import ThreeGlobal.BranchArrowCollision
public import ThreeGlobal.BranchArrowPlace
public import ThreeGlobal.BranchArrowFrame
import Mathlib.Algebra.CharZero.Infinite

/-!
# Inertia permutations have order at most two

Choose a constant chart whose graph coordinates are integral at the
chosen place. Every inertia translate has the same graph reduction.
A three-cycle or longer cycle would contradict the mixed tuple calculation.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Frame
open scoped IntermediateField.algebraAdjoinAdjoin

variable {K L A E ι : Type} [Field K] [Field L] [CommRing A] [Field E]
  [Algebra K L] [Algebra K A] [Algebra K E]
  {n : ℕ} {ar : ι → Arrows n L} {r : VectorZ ι n}
  [CharZero K] [Fintype ι]

theorem Problem.integral_chart (q : Problem K ar r) (X : Fiber ar r)
    (j : A →ₐ[K] L) (hj : Function.Injective j)
    (hc : Branch.Compares (Branch.coordField K (entries ar)) j.toRingHom)
    (ρ : A →ₐ[K] E) [IsLocalHom ρ] :
    ∃ (g : PacketChart K r) (Z : g.Graphs A),
      g.packet (fun v => (Z v).map j) = X.val := by
  obtain ⟨a, U, _, hU, _⟩ := PacketChart.common K X.property.2 X.property.2
  have hp : preserved ar (a.packet U) := hU.symm ▸ X.property.1
  have hn := (rk_nonneg X.val).trans_eq X.property.2
  have ha := (a.generic_parameters q.free hn q.zero hp).2
  choose u Z hZ using fun v => Branch.integral_graph j hj hc ρ (a.gauge v) (U v)
    (fun i k => (IsFractionRing.isAlgebraic_iff (Algebra.adjoin K (Set.range (entries ar)))
      (Branch.coordField K (entries ar)) L).mp (ha (.inl ⟨v, i, k⟩)))
  exact ⟨⟨u⟩, Z, (funext hZ).trans hU⟩

private theorem square_of_repeat {α : Type} (p : Equiv.Perm α) (x : α)
    (h : ¬Function.Injective (fun i : Fin 3 => (p^i.val) x)) : (p^2) x = x := by
  by_contra he
  have h1 : p x ≠ x := fun e => he (by rw [sq, Equiv.Perm.mul_apply, e, e])
  have h2 : (p^2) x ≠ p x := fun e => h1 (p.injective (by
    rw [sq, Equiv.Perm.mul_apply] at e
    exact e))
  apply h
  intro i k e
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.reduceFinMk, pow_zero, pow_one, Equiv.Perm.one_apply] at e ⊢ <;>
    first
    | exact (he e).elim
    | exact (he e.symm).elim
    | exact (h1 e).elim
    | exact (h1 e.symm).elim
    | exact (h2 e).elim
    | exact (h2 e.symm).elim

variable [IsAlgClosed L]

/-- An arbitrary element of divisorial inertia over the affine arrow
space acts by disjoint transpositions and fixed points. -/
theorem Problem.inertia_square (q : Problem K ar r) {f : fixing K ar}
    (h : f ∈ arrowInertia K ar) : (action K ar r f)^2 = 1 := by
  obtain ⟨σ, hσ, rfl⟩ := h
  obtain ⟨T, _, _, _, _, Ω, _, _, j, ρ, x, hj, _, hc, hx, ht, lift⟩ := Branch.model hσ
  let f := restrictToArrows K ar σ
  apply Equiv.Perm.ext
  intro X
  obtain ⟨g, Z, hZ⟩ := q.integral_chart X j hj hc ρ
  choose l hl hl' using lift
  let V (i : Fin 3) : g.Graphs T := fun v => (Z v).map (l i.val)
  have hv (i v) : (V i v).map ρ = (V 0 v).map ρ :=
    Matrix.ext fun a b => (hl' i.val _).trans (hl' 0 _).symm
  let Y (i : Fin 3) := (action K ar r f ^ i.val) X
  have hy (i) : g.packet (fun v => (V i v).map j) = (Y i).val := by
    change _ = ((action K ar r f ^ i.val) X).val
    rw [← map_pow, action_val, ← hZ]
    funext v
    let u := (f^i.val).val
    have he : (V i v).map j = ((Z v).map j).map u.toAlgHom := by
      ext a b
      have eq : (f^i.val).val = (σ^i.val).restrictScalars K := by
        change (restrictToArrows K ar σ ^ i.val).val = _
        rw [← map_pow]
        rfl
      change j (l i.val (Z v a b)) = (f^i.val).val _
      rw [eq]
      exact hl i.val _
    change (g.gauge v).plane ((V i v).map j) =
      conjugatePlane u ((g.gauge v).plane ((Z v).map j))
    rw [he, Gauge.plane_map, conjugatePlane_eq_fieldImage]
    rfl
  exact square_of_repeat (action K ar r f) X (g.no_triple q j hj ρ x hx ht V hv Y hy)

variable [IsAlgClosed K]

theorem Problem.exists_inertia_involution (q : Problem K ar r)
    [Nontrivial (Fiber ar r)] (X : Fiber ar r) :
    ∃ f ∈ arrowInertia K ar, action K ar r f X ≠ X ∧ (action K ar r f)^2 = 1 := by
  obtain ⟨f, hf, h⟩ := q.exists_inertia X
  exact ⟨f, hf, h, q.inertia_square hf⟩

end ThreePlane.Exchange
