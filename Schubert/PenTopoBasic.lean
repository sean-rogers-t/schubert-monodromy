module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Homotopy.Path

@[expose] public section

/-!
# A family of finitely punctured complex lines

The labeling set is local. It may be empty, and no compatibility of
the names on overlapping neighborhoods is required.
-/

noncomputable section
namespace Schubert.PenTopo

open Topology

variable {B : Type*} [TopologicalSpace B]

/-- Near every parameter, the forbidden values form a continuously
labeled finite set with distinct values at the center. -/
def LocalLabels (G : B → ℂ → Prop) : Prop :=
  ∀ b, ∃ U ∈ 𝓝 b, ∃ (ι : Type) (_ : Finite ι) (p : ι → B → ℂ),
    (∀ i, ContinuousOn (p i) U) ∧ Function.Injective (fun i => p i b) ∧
    (∀ c ∈ U, ∀ z, G c z ↔ ∀ i, z ≠ p i c)

/-- The total space of the family of punctured lines. -/
abbrev Total (G : B → ℂ → Prop) := {q : B × ℂ // G q.1 q.2}

/-- View a point of the total space in its fiber. -/
def vertical {G : B → ℂ → Prop} (x : Total G) : {z // G x.val.1 z} :=
  ⟨x.val.2, x.property⟩

/-- The inclusion of a punctured line in the total space. -/
def incl (G : B → ℂ → Prop) (b : B) : C({z // G b z}, Total G) :=
  ⟨fun z => ⟨(b, z.val), z.property⟩,
    (continuous_const.prodMk continuous_subtypeVal).subtype_mk _⟩

end Schubert.PenTopo
