module

public import Schubert.AnalyticSwapLift

@[expose] public section

/-! # Antipodal parameter paths give loops under an even projection -/

namespace Schubert.Analytic
open Set Topology
open scoped Classical

variable {E B : Type*} [TopologicalSpace E] [T2Space E] [TopologicalSpace B]

theorem swap_of_antipodal {T : Type*} [TopologicalSpace T] [Zero T] [Neg T]
    (f : E → B) (s : Set B) (hcover : IsCoveringMap (s.restrictPreimage f))
    (d : ℕ) (count : ∀ b : s, Finite {x // s.restrictPreimage f x = b} ∧
      Nat.card {x // s.restrictPreimage f x = b} = d)
    (Z : T → E) (hZ : Continuous Z) (hf : Continuous (f ∘ Z))
    (even : ∀ t, f (Z t) = f (Z (-t)))
    (ne : ∀ t, t ≠ 0 → Z t ≠ Z (-t))
    (paths : ∀ W ∈ 𝓝 (0 : T), ∃ t : T, t ≠ 0 ∧ JoinedIn (W ∩ (f ∘ Z) ⁻¹' s) t (-t))
    (U : Fin (d-2) → E) (inj : Function.Injective U)
    (over : ∀ i, f (U i) = f (Z 0)) (charts : IsLocalHomeomorphOn f (Set.range U)) :
    ∃ b : s, ∃ γ : FundamentalGroup s b, (hcover.monodromyPerm b γ).IsSwap := by
  refine swap_of_nearby_arcs f s hcover d count (f (Z 0)) ?_ U inj over charts
  intro V hV mem
  obtain ⟨t,nt,γ,hγ⟩ := paths ((f ∘ Z) ⁻¹' V) ((hV.preimage hf).mem_nhds mem)
  refine ⟨Z ∘ γ,hZ.comp γ.continuous,hf.comp γ.continuous,?_,?_,fun x =>
    ⟨(hγ x).2,(hγ x).1⟩⟩
  · simpa only [Function.comp_apply,γ.source,γ.target] using even t
  · simpa only [Function.comp_apply,γ.source,γ.target] using ne t nt

end Schubert.Analytic
