module

public import Schubert.BaseSpan
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-! # Scalar extension reflects subspace membership

A linear functional on the extension field sending one to one gives
a coordinatewise retraction. No finite degree or separability is needed.
-/

namespace Schubert.Global
open Module Descent

variable {K E α β : Type*} [Field K] [Field E] [Algebra K E]

theorem span_reflects (P : Submodule K ((α → K) × (β → K))) (x : (α → K) × (β → K)) :
    mapAmbient (algebraMap K E) x ∈
      Submodule.span E (mapAmbient (algebraMap K E) '' (P : Set _)) ↔ x ∈ P := by
  refine ⟨fun h => ?_,fun hx => Submodule.subset_span ⟨x,hx,rfl⟩⟩
  obtain ⟨l,hl⟩ := Projective.exists_dual_eq_one K (one_ne_zero : (1 : E) ≠ 0)
  let back := fun z : (α → E) × (β → E) => (l ∘ z.1, l ∘ z.2)
  have coeff (a : E) (b : K) : l (a * algebraMap K E b) = l a * b := by
    rw [mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
  have retract (a : E) (w : (α → K) × (β → K)) :
      back (a • mapAmbient (algebraMap K E) w) = l a • w :=
    Prod.ext (funext fun _ => coeff _ _) (funext fun _ => coeff _ _)
  have lift : ∀ a : E, back (a • mapAmbient (algebraMap K E) x) ∈ P := by
    refine Submodule.span_induction (p := fun v _ => ∀ a : E, back (a • v) ∈ P)
      ?_ ?_ ?_ ?_ h
    · rintro _ ⟨w,hw,rfl⟩ a
      rw [retract]
      exact P.smul_mem _ hw
    · intro a
      rw [smul_zero, show back 0 = 0 from
        Prod.ext (funext fun _ => map_zero l) (funext fun _ => map_zero l)]
      exact P.zero_mem
    · intro u v _ _ hu hv a
      have eq : back (a • (u + v)) = back (a • u) + back (a • v) := by
        rw [smul_add]
        exact Prod.ext (funext fun _ => map_add l _ _) (funext fun _ => map_add l _ _)
      rw [eq]
      exact P.add_mem (hu a) (hv a)
    · intro a v _ hv b
      rw [smul_smul]
      exact hv _
  specialize lift 1
  rwa [retract,hl,one_smul] at lift

end Schubert.Global
