module

public import ThreeGlobal.BranchArrowNormal
import Mathlib.Tactic.Module

/-!
# Moving between two critical graph presentations of the same arrows

Interpolate the graph and all three free blocks affinely. The correction
to each ambient arrow is a single lower-left block. It kills the
intersection at the source and takes values in the sum at the target.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Affine ThreePlane.Profile

namespace Branch

variable {K L : Type} [Field K] [Field L] [Algebra K L]

def line {V : Type} [AddCommGroup V] [Module L V] (x y : V) (t : L) : V :=
  x + t • (y - x)

section Vertex

variable {m h n k : ℕ} (g : Gauge K m h) (l : Gauge K n k)
    (X Y : Matrix g.vertex.Cod g.vertex.Dom L)

private theorem chart_test (x : Fin m → L) :
    x ∈ g.plane X ↔
      (g.toChart L *ᵥ x) ∘ Sum.inr = X *ᵥ ((g.toChart L *ᵥ x) ∘ Sum.inl) := by
  rw [Gauge.mem_plane_iff, ← graph_mem_iff]
  have he (v : g.vertex.Amb → L) : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v :=
    funext fun i => by cases i <;> rfl
  rw [he]

private theorem vertical_in_sum (w : g.vertex.Dom → L) :
    g.ofChart L *ᵥ Sum.elim (0 : g.vertex.Dom → L) ((Y-X) *ᵥ w) ∈ g.plane X ⊔ g.plane Y := by
  have he : Sum.elim (0 : g.vertex.Dom → L) ((Y-X) *ᵥ w) = graphColumns Y *ᵥ w - graphColumns X *ᵥ w := by
    rw [graphColumns_apply, graphColumns_apply, Matrix.sub_mulVec]
    funext i
    cases i <;> simp
  rw [he, Matrix.mulVec_sub]
  exact Submodule.sub_mem _ (Submodule.mem_sup_right ⟨w, mulVec_mulVec _ _ _ |>.symm⟩)
    (Submodule.mem_sup_left ⟨w, mulVec_mulVec _ _ _ |>.symm⟩)

theorem plane_between (t : L) :
    g.plane X ⊓ g.plane Y ≤ g.plane (line X Y t) ∧
      g.plane (line X Y t) ≤ g.plane X ⊔ g.plane Y := by
  constructor
  · intro x hx
    obtain ⟨h₁, h₂⟩ := Submodule.mem_inf.mp hx
    rw [chart_test] at h₁ h₂ ⊢
    rw [line, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, ← h₁, ← h₂,
      sub_self, smul_zero, add_zero]
  rintro _ ⟨w, rfl⟩
  have hv := vertical_in_sum g X Y (t • w)
  have he : graphColumns (line X Y t) *ᵥ w =
      graphColumns X *ᵥ w + Sum.elim (0 : g.vertex.Dom → L) ((Y-X) *ᵥ (t • w)) := by
    rw [graphColumns_apply, graphColumns_apply, line, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_smul]
    funext i
    cases i <;> simp
  rw [mulVecLin_apply, ← mulVec_mulVec, he, Matrix.mulVec_add]
  exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨w, (mulVec_mulVec _ _ _).symm⟩) hv

variable (X' Y' : Matrix l.vertex.Cod l.vertex.Dom L)
    (M : Matrix (Fin n) (Fin m) L)

theorem move_arrow (t : L)
    (h : Carries M (g.plane X) (l.plane X')) (k : Carries M (g.plane Y) (l.plane Y')) :
    ∃ N : Matrix (Fin n) (Fin m) L,
      Carries N (g.plane (line X Y t)) (l.plane (line X' Y' t)) ∧
      (∀ x ∈ g.plane X ⊓ g.plane Y, (N-M) *ᵥ x = 0) ∧
      (∀ x, (N-M) *ᵥ x ∈ l.plane X' ⊔ l.plane Y') ∧
      (g.arrow l N).toBlocks₁₁ = (g.arrow l M).toBlocks₁₁ ∧
      (g.arrow l N).toBlocks₁₂ = (g.arrow l M).toBlocks₁₂ ∧
      (g.arrow l N).toBlocks₂₂ = (g.arrow l M).toBlocks₂₂ := by
  let A := g.arrow l M
  let U := A.toBlocks₁₁ + A.toBlocks₁₂ * X
  let V := A.toBlocks₁₁ + A.toBlocks₁₂ * Y
  let C := (t * (t - 1)) • ((Y' - X') * (V - U))
  let B := fromBlocks A.toBlocks₁₁ A.toBlocks₁₂ (A.toBlocks₂₁ + C) A.toBlocks₂₂
  let N := g.unarrow l B
  have eq : g.arrow l N = B := g.arrow_unarrow l _
  have step (x : Fin m → L) :
      (N-M) *ᵥ x = l.ofChart L *ᵥ Sum.elim (0 : l.vertex.Dom → L)
        ((Y'-X') *ᵥ ((t * (t-1)) • ((V-U) *ᵥ ((g.toChart L *ᵥ x) ∘ Sum.inl)))) := by
    have e : B - A = fromBlocks 0 0 C 0 := by
      ext i j
      cases i <;> cases j <;> simp [B, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]
    have e' : N-M = g.unarrow l (B-A) := by
      rw [Gauge.unarrow, Matrix.mul_sub, Matrix.sub_mul]
      exact congrArg (N - ·) (g.unarrow_arrow l M).symm
    let z := g.toChart L *ᵥ x
    have ez : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) :=
      funext fun i => by cases i <;> rfl
    rw [e', e, Gauge.unarrow, ← mulVec_mulVec, ← mulVec_mulVec]
    change l.ofChart L *ᵥ (fromBlocks 0 0 C 0 *ᵥ z) = _
    conv_lhs => rw [ez, fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec,
      Matrix.zero_mulVec, add_zero, add_zero]
    rw [show C = _ from rfl, Matrix.smul_mulVec, ← mulVec_mulVec, Matrix.mulVec_smul]
    rfl
  refine ⟨N, ?_, ?_, ?_, by rw [eq]; rfl, by rw [eq]; rfl, by rw [eq]; rfl⟩
  · have hx : A.toBlocks₂₁ + A.toBlocks₂₂ * X = X' * U :=
      (graphCarries_iff _ _ _).mp ((g.carries_iff l _ _ _).mp h)
    have hy : A.toBlocks₂₁ + A.toBlocks₂₂ * Y = Y' * V :=
      (graphCarries_iff _ _ _).mp ((g.carries_iff l _ _ _).mp k)
    rw [g.carries_iff, eq, show B = _ from rfl, graphCarries_blocks]
    have e (D) : A.toBlocks₁₁ + D * line X Y t =
        line (A.toBlocks₁₁ + D * X) (A.toBlocks₁₁ + D * Y) t := by
      simp only [line, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub]
      module
    have eb : A.toBlocks₂₁ + C + A.toBlocks₂₂ * line X Y t =
        line (X' * U) (Y' * V) t + C := by
      rw [← hx, ← hy]
      simp only [line, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub]
      module
    rw [eb, e A.toBlocks₁₂]
    change _ = line X' Y' t * line U V t
    simp only [C, line, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul]
    module
  · intro x hx
    have hx' := (chart_test g X x).mp hx.1
    have hy' := (chart_test g Y x).mp hx.2
    rw [step, show V = _ from rfl, show U = _ from rfl, add_sub_add_left_eq_sub,
      ← Matrix.mul_sub, ← mulVec_mulVec, Matrix.sub_mulVec Y X, ← hx', ← hy', sub_self,
      Matrix.mulVec_zero, smul_zero, Matrix.mulVec_zero]
    have hz : Sum.elim (0 : l.vertex.Dom → L) (0 : l.vertex.Cod → L) = 0 :=
      funext fun i => by cases i <;> rfl
    rw [hz, Matrix.mulVec_zero]
  intro x
  rw [step]
  exact vertical_in_sum l X' Y' _

end Vertex

end Branch

end ThreePlane.Exchange
