module

public import ThreeCover.HeightOne
public import ThreePlane.SchubertFiber

/-!
Replace the transverse witness by the existence of a single solution at
algebraically independent frames. At a height-one specialization, the
transcendence bound is a consequence of the height assumption itself.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Frame

open Module MvPolynomial

variable {K L E ι : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]
  [Field E] [Algebra K E]
variable {n k m : ℕ} {a : ι → Fin k → ℕ}
  {g : ι → Frame L (Fin n)} {g₀ : ι → Frame E (Fin n)}

theorem independent_velocity (hi : AlgebraicIndependent K (flagEntries g₀)) :
    Function.Surjective (flagVelocity K g₀) := by
  intro Y
  obtain ⟨δ, hδ⟩ := parameterMap_surjective hi (flagEval g₀ Y)
  refine ⟨δ, ?_⟩
  funext i
  apply (g₀ i).ext
  intro j
  funext l
  exact (logVelocity_apply (g₀ i) δ j l).trans (congrFun hδ (i,j,l))

theorem independent_transverse (hi : AlgebraicIndependent K (flagEntries g₀))
    (a : ι → Fin k → ℕ) (m) (H : Submodule E (Fin n → E)) :
    JointTransverse H (steps g₀ a m) := by
  intro Y
  obtain ⟨δ, rfl⟩ := independent_velocity hi Y
  obtain ⟨X, hx⟩ := (connection (Fin n) δ).lift H
  refine ⟨X, ?_⟩
  apply velocity_joint K H g₀ (fun i j => {x | x.val < prescribedPivots m (a i) j})
  exact ⟨δ, rfl, hx⟩

/-- Any generic solution supplies the witness. There is no requirement to
find one solution by hand that is known in advance to be transverse. -/
theorem positive_of_independent (hi : AlgebraicIndependent K (flagEntries g₀))
    (h₀ : ∃ H, Solution g₀ a m H) : Positive E a n m := by
  obtain ⟨H,h⟩ := h₀
  exact ⟨g₀,H,h,independent_transverse hi a m H⟩

variable [Fintype ι]

/-- All-rank theorem. A height-one input supporting a critical solution
has a common normal with image of dimension at least two and every
nonzero vertical tangent map has rank at least two. -/
theorem height_one_conormal (p : Shape a n m)
    (hi : AlgebraicIndependent K (flagEntries g₀)) (h₀ : ∃ H, Solution g₀ a m H)
    (ht : (aeval (R := K) (flagEntries g)).ker.height = 1)
    {H : Submodule L (Fin n → L)} (h : Solution g a m H)
    (c : Critical H (steps g a m)) :
    ∃ (ω : Dual L (ι → End L (Fin n → L))) (A : ι → End L (Fin n → L)),
      Represents ω A ∧ 2 ≤ finrank L (shared A) ∧
      ∀ P, Solution g a m P → ∀ X, CriticalAt P (steps g a m) X →
        Normal P (steps g a m) ω ∧ shared A ≤ P ∧ 2 ≤ finrank L (action P X).range := by
  have w := positive_of_independent hi h₀
  have d := divisorial_of_height_one ht
  obtain ⟨ω,A,ha,hd,hall⟩ := generic_shared p w d h c
  refine ⟨ω,A,ha,hd,fun P hp X hx => ?_⟩
  obtain ⟨hn,he⟩ := hall P hp ⟨X,hx⟩
  exact ⟨hn,he,tangent_rank p w d hp hx⟩

/-- The actual graph-chart rings at a height-one tuple in rank ≤ 3. -/
theorem height_one_branch (p : Shape a n m)
    (hi : AlgebraicIndependent K (flagEntries g₀)) (h₀ : ∃ H, Solution g₀ a m H)
    (ht : (aeval (R := K) (flagEntries g)).ker.height = 1)
    (hk : k ≤ 3) {H : Submodule L (Fin n → L)} (h : Solution g a m H)
    (c : Critical H (steps g a m)) :
    (solutions g a m).Finite ∧ Nonempty (h.fiberRing ≃ₐ[L] DualNumber L) ∧
      ∀ P, ∀ hp : Solution g a m P, P ≠ H →
        ¬Critical P (steps g a m) ∧ Nonempty (hp.fiberRing ≃ₐ[L] L) :=
  ⟨solutions_finite p (positive_of_independent hi h₀) (divisorial_of_height_one ht) hk,
    divisor_fiber p (positive_of_independent hi h₀) (divisorial_of_height_one ht) hk h c⟩

end ThreePlane.Frame
