import Schubert.BValStraighten
import Schubert.BValMatchings
import Schubert.BValRam

open Schubert.BVal

#print Hemispheres
#print Labels
#check ram_count
#check straighten
#check lower_bound
#print axioms ram_count
#print axioms straighten
#print axioms Labels.on_arc
#print axioms Labels.cycle
#print axioms Labels.small
#print axioms Labels.connected
#print axioms matchings
#print axioms lower_bound

section
open Metric Set
variable {X Y : Type} [TopologicalSpace Y] [T2Space Y] {d : ℕ}

/-- A consumer of the bound can give continuous lifted squares, with
surjectivity at the exceptional parameters and injectivity elsewhere. -/
example (p : Y → X) (D : Set X) (F : Bool → ℝ × ℝ → X) (T : Finset ℝ)
    (A : Bool → Fin d → ℝ × ℝ → Y) (B : Hemispheres D T F)
    (ca : ∀ b i, ContinuousOn (A b i) (closedBall 0 1))
    (over : ∀ b i x, x ∈ closedBall 0 1 → p (A b i x) = F b x)
    (inj : ∀ b x, x ∈ closedBall 0 1 → F b x ∉ D → Function.Injective (fun i => A b i x))
    (all : ∀ b x, x ∈ closedBall 0 1 → ∀ y, p y = F b x → ∃ i, A b i x = y)
    (conn : IsPreconnected (p ⁻¹' Dᶜ))
    (size : ∀ b ∈ D, Nat.card (p ⁻¹' {b}) + 1 = d) :
    2*d ≤ D.ncard + 2 := by
  have L : Labels p D F A := ⟨ca,over,inj,all⟩
  exact lower_bound B L conn size
end

