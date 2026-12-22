module

public import Schubert.Incidence

@[expose] public section

/-!
# A prescribed point induces a pencil in the quotient

Let the ambient space be V × 𝕜, let z lie outside an input U ≤ V, and write
ℓ(t) = 𝕜(tz,1). The projection (x,c) ↦ x − c(tz) has kernel ℓ(t).
The fixed graph (x,−φ(x)) over U projects to x + t φ(x) z.
The point and the projected input both vary, on opposite sides of the same
equivalence. No open-set or monodromy assumptions enter this construction.
-/
noncomputable section
open Module
namespace Schubert.Pencil

variable {𝕜 V ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- Affine point on the line joining (0,1) to (z,0). -/
def point (z : V) (t : 𝕜) : Submodule 𝕜 (V × 𝕜) :=
  Submodule.span 𝕜 {(t • z, (1 : 𝕜))}

/-- The quotient projection in a fixed trivialization. -/
def project (z : V) (t : 𝕜) : (V × 𝕜) →ₗ[𝕜] V :=
  LinearMap.fst 𝕜 V 𝕜 - (LinearMap.snd 𝕜 V 𝕜).smulRight (t • z)

@[simp] theorem project_apply (z : V) (t : 𝕜) (x : V) (c : 𝕜) :
    project z t (x,c) = x - c • (t • z) := rfl

theorem project_surjective (z : V) (t : 𝕜) : Function.Surjective (project z t) :=
  fun x => ⟨(x,0), by simp⟩

theorem project_ker (z : V) (t : 𝕜) : LinearMap.ker (project z t) = point z t := by
  ext ⟨x,c⟩
  rw [LinearMap.mem_ker, project_apply, sub_eq_zero, point, Submodule.mem_span_singleton]
  constructor
  · intro h
    exact ⟨c, Prod.ext h.symm (by simp)⟩
  · rintro ⟨a, ha⟩
    have h₁ := congrArg Prod.fst ha
    have h₂ := congrArg Prod.snd ha
    change a • (t • z) = x at h₁
    change a • (1 : 𝕜) = c at h₂
    rw [smul_eq_mul, mul_one] at h₂
    exact h₂ ▸ h₁.symm

theorem point_rank (z : V) (t : 𝕜) : finrank 𝕜 (point z t) = 1 :=
  finrank_span_singleton (show (t • z, (1 : 𝕜)) ≠ 0 from
    fun eq => one_ne_zero (congrArg Prod.snd eq))

/-- The graph embedding is independent of t. -/
def up (φ : V →ₗ[𝕜] 𝕜) : V →ₗ[𝕜] (V × 𝕜) :=
  LinearMap.id.prod (-φ)

def move (z : V) (φ : V →ₗ[𝕜] 𝕜) (t : 𝕜) : V →ₗ[𝕜] V :=
  LinearMap.id + φ.smulRight (t • z)

@[simp] theorem move_apply (z : V) (φ : V →ₗ[𝕜] 𝕜) (t : 𝕜) (x : V) :
    move z φ t x = x + φ x • (t • z) := rfl

theorem up_injective (φ : V →ₗ[𝕜] 𝕜) : Function.Injective (up φ) :=
  fun _ _ eq => congrArg Prod.fst eq

theorem projection_identity (z : V) (φ : V →ₗ[𝕜] 𝕜) (t : 𝕜) :
    (project z t).comp (up φ) = move z φ t := by
  ext x
  change x - (-φ x) • (t • z) = x + φ x • (t • z)
  rw [neg_smul, sub_neg_eq_add]

theorem projected_graph (z : V) (φ : V →ₗ[𝕜] 𝕜) (t : 𝕜) (U : Submodule 𝕜 V) :
    (U.map (up φ)).map (project z t) = U.map (move z φ t) := by
  rw [← Submodule.map_comp, projection_identity]

@[simp] theorem move_zero (z : V) (t : 𝕜) : move z (0 : V →ₗ[𝕜] 𝕜) t = LinearMap.id := by
  ext x
  simp

/-- One assumption handles both the moving downstairs input and fixed inputs. -/
theorem move_no_kernel {z : V} {φ : V →ₗ[𝕜] 𝕜} {U : Submodule 𝕜 V}
    (ok : φ = 0 ∨ z ∉ U) (t : 𝕜) {x : V} (hx : x ∈ U)
    (heq : move z φ t x = 0) : x = 0 := by
  rcases ok with rfl | hz
  · simpa using heq
  rw [move_apply, smul_smul, add_eq_zero_iff_eq_neg] at heq
  by_cases hc : φ x * t = 0
  · simpa [hc] using heq
  have hm : (φ x * t) • z ∈ U := by
    rw [← neg_neg ((φ x * t) • z), ← heq]
    exact U.neg_mem hx
  exact (hz ((U.smul_mem_iff hc).mp hm)).elim

theorem graph_avoids {z : V} {φ : V →ₗ[𝕜] 𝕜} {U : Submodule 𝕜 V}
    (ok : φ = 0 ∨ z ∉ U) (t : 𝕜) :
    Disjoint (U.map (up φ)) (LinearMap.ker (project z t)) := by
  apply Submodule.disjoint_def.mpr
  rintro _ ⟨x,hx,rfl⟩ h
  have hp : (project z t).comp (up φ) x = 0 := LinearMap.mem_ker.mp h
  rw [projection_identity] at hp
  rw [move_no_kernel ok t hx hp, map_zero]

/-- All finite parameters, all k, and any family of inputs. If exactly one
functional is nonzero then only that input moves downstairs. -/
def movingPointEquiv [FiniteDimensional 𝕜 V] (k : ℕ) (z : V)
    (U : ι → Submodule 𝕜 V) (φ : ι → V →ₗ[𝕜] 𝕜)
    (ok : ∀ i, φ i = 0 ∨ z ∉ U i) (t : 𝕜) :
    Through (point z t) (k+1) (fun i => (U i).map (up (φ i))) ≃
      Solutions k (fun i => (U i).map (move z (φ i) t)) := by
  have e := quotientSolutions (project z t) (project_surjective z t) k
    (fun i => (U i).map (up (φ i))) (fun i => graph_avoids (ok i) t)
  have hdim : finrank 𝕜 (LinearMap.ker (project z t)) = 1 := by
    rw [project_ker, point_rank]
  rw [hdim] at e
  simp only [project_ker, projected_graph] at e
  exact e

end Schubert.Pencil
