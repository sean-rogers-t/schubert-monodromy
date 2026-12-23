module

public import ThreePlane.Chart
public import ThreePlane.MinorLift

/-!
A jet of the actual graph-chart equations must satisfy the lifting
condition. The first-order case follows by substituting t² into a
first-order jet, reusing exactly the same minor calculation.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.PlaneChart

open Module

variable {L A V : Type*} [Field L] [CommRing A] [Algebra L A]
  [AddCommGroup V] [Module L V] [FiniteDimensional L V]
variable {π : A →ₐ[L] L} {H P : Submodule L V} {B : PlaneChart π H}
  {d e : Dual L A} {T Z : End L V} {j : ℕ}

theorem RankLE.second (hr : B.RankLE P (finrank L H - j))
    (he : finrank L ↥(H ⊓ P) = j)
    (ht : B.Realizes d T) (hu : B.Realizes e Z)
    (h₁ : ∀ x y, d (x*y) = π x * d y + d x * π y)
    (h₂ : ∀ x y, e (x*y) = π x * e y + d x * d y + e x * π y) :
    SecondLift H P T Z := by
  apply secondLift_of_spanning_minors
    (φ := (Subtype.val : P.dualAnnihilator → Dual L V)) (x := (Subtype.val : H → V))
    (by
      change Submodule.span L ((↑(LinearMap.range P.dualAnnihilator.subtype) : Set (Dual L V))) = _
      rw [Submodule.range_subtype, Submodule.span_eq]) (by simp) he
  intro r c
  refine expansion_dvd h₁ h₂ (hr (fun i => (r i).val) (fun i => (r i).property) (fun j => c j)) ?_
  intro i l
  change minorEntry T Z (r i) (c l) = expansion π d e (B.entry (r i) (c l))
  rw [minorEntry, expansion, B.residue, ht _ _, hu _ _]

theorem RankLE.first (hr : B.RankLE P (finrank L H - j))
    (he : finrank L ↥(H ⊓ P) = j)
    (ht : B.Realizes d T)
    (h₁ : ∀ x y, d (x*y) = π x * d y + d x * π y) :
    ∀ v ∈ H ⊓ P, T v ∈ H ⊔ P := by
  have h := hr.second he realizes_zero ht
    (by intros; simp) (by intro x y; simpa using h₁ x y)
  intro v hv
  obtain ⟨_, _, _, hq⟩ := h v hv
  simpa using hq

end ThreePlane.PlaneChart
