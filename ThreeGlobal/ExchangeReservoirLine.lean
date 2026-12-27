module

public import ThreeGlobal.BranchIncidence
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The morphism line and field embeddings

A fixed nonzero morphism spans the morphisms after a field extension
exactly when it spans before extension. Linear forms on the larger
field detect all the proportionality equations.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Branch.Reservoir

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover Obstruction Block Incidence

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
    {n : ℕ} {h z : ArmVertex ι n → ℕ} {H : Family h L} {Z : Family z L}
    {N : VertexMaps h z L}

theorem line_lift (f : L →ₐ[K] E) (ne : N ≠ 0)
    (line : ∀ X, Intertwines H Z X → ∃ c : L, X = c • N) :
    ∀ Y, Intertwines (fun e => (H e).map f) (fun e => (Z e).map f) Y →
      ∃ c : E, Y = c • (fun v => (N v).map f) := by
  intro Y hY
  let : Algebra L E := f.toRingHom.toAlgebra
  have pair (D : E →ₗ[L] L) : ∃ c : L, (fun v => (Y v).map D) = c • N := by
    apply line
    intro e
    have d (x : E) (c : L) : D (f c * x) = c * D x := D.map_smul c x
    have d' (x : E) (c : L) : D (x * f c) = D x * c := by rw [mul_comm,d,mul_comm]
    ext i j
    have t := congrArg (fun A => D (A i j)) (hY e)
    simp only [Matrix.mul_apply,Matrix.map_apply,map_sum,d,d'] at t
    exact t
  have pivot : ∃ v i j, N v i j ≠ 0 := by
    by_contra! h
    exact ne (funext fun v => Matrix.ext fun i j => h v i j)
  obtain ⟨a,k,l,ha⟩ := pivot
  refine ⟨Y a k l / f (N a k l),?_⟩
  funext v
  ext i j
  change Y v i j = Y a k l / f (N a k l) * f (N v i j)
  rw [div_mul_eq_mul_div,eq_div_iff ((map_ne_zero_iff f f.injective).mpr ha)]
  by_contra hn
  obtain ⟨D,nd⟩ := Module.Projective.exists_dual_ne_zero L (sub_ne_zero.mpr hn)
  have d (x : E) (c : L) : D (x * f c) = D x * c := by
    rw [mul_comm,mul_comm (D x)]
    exact D.map_smul c x
  obtain ⟨c,hc⟩ := pair D
  have q (v i j) : D (Y v i j) = c * N v i j := congrArg (fun A => A v i j) hc
  apply nd
  rw [map_sub,d,d,q,q,mul_assoc,mul_assoc,mul_comm (N v i j),sub_self]

theorem line_reflect (f : L →ₐ[K] E)
    (line : ∀ Y, Intertwines (fun e => (H e).map f) (fun e => (Z e).map f) Y →
      ∃ c : E, Y = c • (fun v => (N v).map f)) :
    ∀ X, Intertwines H Z X → ∃ c : L, X = c • N := by
  intro X hX
  let : Algebra L E := f.toRingHom.toAlgebra
  obtain ⟨c,hc⟩ := line _ (extend_intertwiner f hX)
  obtain ⟨D,hd⟩ := Module.Projective.exists_dual_eq_one L (one_ne_zero : (1 : E) ≠ 0)
  refine ⟨D c,?_⟩
  have d (x : E) (c : L) : D (x * f c) = D x * c := by
    rw [mul_comm,mul_comm (D x)]
    exact D.map_smul c x
  funext v
  ext i j
  have q : f (X v i j) = c * f (N v i j) := congrArg (fun A => A v i j) hc
  have t := congrArg D q
  rw [d,← one_mul (f (X v i j)),d,hd,one_mul] at t
  exact t

end ThreePlane.Exchange.Branch.Reservoir
