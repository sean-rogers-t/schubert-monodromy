module

public import Schubert.UnmarkedJacobianAll

@[expose] public section

/-!
# Transversality is rigidity of the actual unmarked determinant tests

For a positive special Schubert problem of total size km, the usual
transverse locus equals the locus with no nonconstant based dual-number
lift of any solution over fixed inputs. This statement requires neither
a chart nor the line-intersection or finiteness hypotheses. Larger
intersections automatically give nonconstant lifts.
-/

noncomputable section
namespace Schubert.FirstOrder
open Global Descent Witness DualNumber Intrinsic Module

universe u
variable {K α β ι : Type u} [Field K] [Fintype α] [Fintype β]
    {n : ℕ} {c : ι → ℕ} (H : Plane K α β n) (B : Inputs K α β c)

/-- The constant lift satisfies the unmarked determinant equations at
every ordinary incidence point. -/
def zeroLift (dim : 0 < Fintype.card α + Fintype.card β)
    (meets : ∀ i, Meets H.toSubmodule (B i).toSubmodule) : Vertical H B := by
  refine ⟨stationary H,fun i => ?_⟩
  obtain ⟨x,hp,hh,nx⟩ := meets i
  obtain ⟨g,hg⟩ := dual_line_through (pureVec x) nx
  obtain ⟨L,eq⟩ := line_span _ _ hg
  apply det_of_line (dual K).toRingHom (detects_units (dual K) dual_nil) dim _ _ L
  rw [eq,Submodule.span_singleton_le_iff_mem]
  exact ⟨pure_mem H ⟨x,hh⟩,pure_mem (B i) ⟨x,hp⟩⟩

theorem vertical_unique (dim : 0 < Fintype.card α + Fintype.card β)
    (meets : ∀ i, Meets H.toSubmodule (B i).toSubmodule) :
    Subsingleton (Vertical H B) ↔
      ∀ U : Plane K[ε] α β n, mapPlane (dual K).toRingHom U = H →
        (∀ i, Determinantal U (mapPlane (algebraMap K K[ε]) (B i))) →
          U = mapPlane (algebraMap K K[ε]) H := by
  constructor
  · intro hs U red det
    exact congrArg (fun z : Vertical H B => z.val.val)
      (Subsingleton.elim ⟨⟨U,red⟩,det⟩ (zeroLift H B dim meets))
  · intro h
    exact ⟨fun U W => Subtype.ext (Subtype.ext
      ((h U.val.val U.val.property U.property).trans (h W.val.val W.val.property W.property).symm))⟩

end Schubert.FirstOrder

namespace Schubert.Analytic
open FirstOrder Global Module Descent DualNumber Witness

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (hk : 0 < Fintype.card α) (pos : ∀ i, 0 < a i)
    (cap : ∀ i, a i ≤ Fintype.card β) (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (B : Space α β a)

include hk pos cap total

theorem transverse_iff_rigid :
    Transverse (a:=a) B ↔ ∀ H : Solutions (Fintype.card α) (underlying B),
      Subsingleton (Vertical (Sheets.plane H) B) := by
  have dim : finrank ℂ ((α → ℂ) × (β → ℂ)) = Fintype.card α + Fintype.card β := by
    rw [finrank_prod,finrank_pi,finrank_pi]
  have rank (i) : finrank ℂ (B i).toSubmodule + a i = Fintype.card β + 1 := by
    have h := GrassField.dimension (B i)
    rw [finrank_prod,finrank_pi,finrank_pi] at h
    unfold Model.inputRanks at h
    have := cap i
    omega
  rw [transverse_iff_lines_rigid hk cap total]
  exact forall_congr' fun H => ⟨And.right, fun rigid =>
    ⟨rigid_lines (Sheets.plane H) B (Nat.add_pos_left hk _) H.property.2 dim H.property.1
      rank pos total rigid,rigid⟩⟩

/-- An explicit, unbundled first-order criterion. The determinants are
tested in the nonreduced ring, with all input planes held constant. -/
theorem transverse_dual :
    Transverse (a:=a) B ↔ ∀ H : Solutions (Fintype.card α) (underlying B),
      ∀ U : Plane ℂ[ε] α β (Fintype.card β), mapPlane (dual ℂ).toRingHom U = Sheets.plane H →
        (∀ i, Determinantal U (mapPlane (algebraMap ℂ ℂ[ε]) (B i))) →
          U = mapPlane (algebraMap ℂ ℂ[ε]) (Sheets.plane H) := by
  rw [transverse_iff_rigid hk pos cap total]
  exact forall_congr' fun H => vertical_unique (Sheets.plane H) B
    (Nat.add_pos_left hk _) H.property.2

end Schubert.Analytic
