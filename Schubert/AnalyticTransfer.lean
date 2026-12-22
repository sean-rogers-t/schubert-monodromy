module

public import Schubert.AnalyticFrameMotion

@[expose] public section

/-!
# Action on the actual solution subspaces

The fundamental group acts by lifting loops in the incidence
projection and reading off the second coordinate of the endpoint.
A continuous map on the framed solutions identifies one entire fiber.
-/

noncomputable section
namespace Schubert.Analytic
open Global

variable {α β ι : Type} [Fintype α] [Fintype β] {a : ι → ℕ}

def action (cov : IsCoveringMap (project α β a)) (B : Locus α β a) :
    FundamentalGroup (Locus α β a) B →*
      Equiv.Perm (Solutions (Fintype.card α) (underlying B.val)) :=
  (solutions B).permCongrHom.toMonoidHom.comp (cov.monodromyPerm B)

theorem action_apply (cov : IsCoveringMap (project α β a)) (B : Locus α β a)
    (γ : FundamentalGroup (Locus α β a) B)
    (P : Solutions (Fintype.card α) (underlying B.val)) :
    (action cov B γ P).val =
      (cov.monodromyPerm B γ ((solutions B).symm P)).val.val.2.toSubmodule := rfl

theorem action_full (cov : IsCoveringMap (project α β a)) (B : Locus α β a)
    (h : Function.Surjective (cov.monodromyPerm B)) :
    Function.Surjective (action cov B) :=
  (solutions B).permCongrHom.surjective.comp h

variable [Fintype ι]

theorem unframed_at (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (cov : IsCoveringMap (projection ℂ α β a)) (cov' : IsCoveringMap (project α β a))
    (cs : Continuous (toIncidence hk hm cap total))
    (ct : Continuous (toLocus hk hm cap total))
    (y : Base ℂ α β a) (full : Function.Surjective (cov.monodromyPerm y)) :
    Function.Surjective (cov'.monodromyPerm (toLocus hk hm cap total y)) := by
  exact full_transfer cov cov' _ _ cs ct (fun _ => rfl) y (frameFiber hk hm cap total y)
    (frameFiber_eq hk hm cap total) full

end Schubert.Analytic
