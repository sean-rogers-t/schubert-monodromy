module

public import ThreePlane.Isolated
public import ThreePlane.IsolationCharts

/-!
The graph-chart fiber theorem. The hypotheses concern independent flag
frames over a characteristic-zero extension and one transverse reference
solution. The conclusion specifies every point of the geometric fiber
when the extension field is algebraically closed.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Frame

open Module

variable {K L F ι : Type*} [Field K] [Field L] [Algebra K L] [CharZero K] [Field F]
variable {n k m : ℕ} {a : ι → Fin k → ℕ} {g : ι → Frame L (Fin n)}
variable {H : Submodule L (Fin n → L)} [Fintype ι]

/-- Noncritical solutions form a finite set in every rank. -/
theorem regular_finite (p : Shape a n m) (d : Divisorial K g) :
    {P | Solution g a m P ∧ ¬ Critical P (steps g a m)}.Finite := by
  refine Affine.finite_of_row_charts (k := k) (S := {P | Solution g a m P ∧
    ¬ Critical P (steps g a m)}) (fun _ h => h.1.1) ?_
  intro f
  refine (regularChart_finite p d f).subset ?_
  exact fun _ h => ⟨h.1.1, h.1.2, h.2⟩

/-- In small rank there is at most one additional solution. -/
theorem solutions_finite (p : Shape a n m) (w : Positive F a n m)
    (d : Divisorial K g) (hk : k ≤ 3) : (solutions g a m).Finite := by
  have hr := regular_finite p d
  by_cases c : ∃ H, Solution g a m H ∧ Critical H (steps g a m)
  · obtain ⟨P,hp,cp⟩ := c
    refine (hr.insert P).subset ?_
    intro H h
    by_cases hc : Critical H (steps g a m)
    · exact Or.inl (unique_critical p w d hk hp cp h hc)
    exact Or.inr ⟨h,hc⟩
  exact hr.subset fun H h => ⟨h, fun ht => c ⟨H,h,ht⟩⟩

/-- The presence of a critical plane forces transcendence defect exactly
one. In particular the theorem separates generic and divisorial inputs. -/
theorem critical_defect (p : Shape a n m) (d : Divisorial K g)
    (h : Solution g a m H) (c : Critical H (steps g a m)) :
    (Algebra.trdeg K (IntermediateField.adjoin K (Set.range (flagEntries g)))).toNat + 1 =
      Fintype.card ι * n * n := by
  have hdim : finrank L (ι → End L (Fin n → L)) = Fintype.card ι * n * n := by
    rw [finrank_pi_fintype]
    simp [finrank_linearMap, mul_assoc]
  have hlt := c.image_lt (expected p d h)
  have hle := Submodule.finrank_mono
    (Submodule.map_mono (f := LinearMap.snd L _ _) (motions p d h).sub)
  change finrank L ((velocities K H g).map (LinearMap.snd L _ _)) ≤
    finrank L (flagImage H (steps g a m)) at hle
  rw [projected_velocities] at hle
  apply le_antisymm
  · rw [← parameterMap_finrank K, ← coordinates, LinearMap.range_comp]
    have hx := Submodule.finrank_map_le (flagEval g) (flagVelocity K g).range
    omega
  rw [← hdim]
  exact d

/-- Main local result. For rank two and three there are finitely many
solutions. If the set contains a critical plane, that point has local
algebra L[ε]/(ε²) and every other point is simple. Without a critical
plane all solutions are simple. -/
theorem schubert_fiber (p : Shape a n m) (w : Positive F a n m)
    (d : Divisorial K g) (hk : k ≤ 3) :
    (solutions g a m).Finite ∧
    ((∀ H, ∀ h : Solution g a m H, ¬Critical H (steps g a m) ∧ Nonempty (h.fiberRing ≃ₐ[L] L)) ∨
    (∃ H, ∃ h : Solution g a m H, Critical H (steps g a m) ∧
      Nonempty (h.fiberRing ≃ₐ[L] DualNumber L) ∧
      ∀ P, ∀ hp : Solution g a m P, P ≠ H →
        ¬Critical P (steps g a m) ∧ Nonempty (hp.fiberRing ≃ₐ[L] L))) := by
  refine ⟨solutions_finite p w d hk, ?_⟩
  by_cases c : ∃ H, Solution g a m H ∧ Critical H (steps g a m)
  · obtain ⟨H,h,hc⟩ := c
    exact Or.inr ⟨H,h,hc,divisor_fiber p w d hk h hc⟩
  left
  intro H h
  have hn : ¬Critical H (steps g a m) := fun hc => c ⟨H,h,hc⟩
  exact ⟨hn,h.simple p d hn⟩

end ThreePlane.Frame
