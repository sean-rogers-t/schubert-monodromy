module

public import Schubert.PairMovement
public import Mathlib.Topology.Algebra.Field

@[expose] public section

/-!
# Continuity of rational coordinates on independent inputs

All denominators stay nonzero because each evaluation is a field
embedding. This includes inverse steps nested inside a rational
expression.
-/

noncomputable section
namespace Schubert.Pair
open IntermediateField

variable {k K σ T : Type} [Field k] [Field K] [Algebra k K] [TopologicalSpace K]
  [IsTopologicalDivisionRing K] [TopologicalSpace T]

theorem transport_continuous {x : σ → K} (hx : AlgebraicIndependent k x)
    (v : T → σ → K) (ct : Continuous v) (hv : ∀ t, AlgebraicIndependent k (v t))
    (u : adjoin k (Set.range x)) :
    Continuous (fun t => transport hx (hv t) u) := by
  let E := adjoin k (Set.range x)
  let φ := fun t => transport hx (hv t)
  obtain ⟨u,hu⟩ := u
  refine adjoin_induction k (motive:=fun a h =>
    Continuous (fun t => φ t (⟨a,h⟩ : E))) ?_ ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨i,rfl⟩
    change Continuous (fun t => transport hx (hv t) (restrict k x i))
    simp only [transport_apply]
    exact (continuous_apply i).comp ct
  · intro a
    change Continuous (fun t => φ t (algebraMap k E a))
    rw [show (fun t => φ t (algebraMap k E a)) = fun _ => algebraMap k K a from
      funext fun t => (φ t).commutes a]
    exact continuous_const
  · intro a b ha hb ca cb
    change Continuous (fun t => φ t ((⟨a,ha⟩ : E) + (⟨b,hb⟩ : E)))
    simp only [map_add]
    exact ca.add cb
  · intro a ha ca
    change Continuous (fun t => φ t ((⟨a,ha⟩ : E)⁻¹))
    by_cases az : (⟨a,ha⟩ : E) = 0
    · simp only [az,inv_zero,map_zero]
      exact continuous_const
    simp only [map_inv₀]
    exact ca.inv₀ (fun t => (map_ne_zero_iff (φ t) (φ t).injective).mpr az)
  · intro a b ha hb ca cb
    change Continuous (fun t => φ t ((⟨a,ha⟩ : E) * (⟨b,hb⟩ : E)))
    simp only [map_mul]
    exact ca.mul cb

theorem interpolate_continuous (x y : σ → K) : Continuous (interpolate x y) :=
  continuous_pi fun _ => continuous_const.add (continuous_id.mul continuous_const)

end Schubert.Pair
