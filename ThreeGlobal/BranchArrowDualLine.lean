module

public import ThreeGlobal.BranchArrowSupport
public import ThreeGlobal.ExchangePairGraph
import Mathlib.Tactic.Module

/-!
# A line of pairs with fixed mixed coordinates

Keep the first graph and the mixed arrow blocks fixed, and move the
second graph and the ambient arrows along the same affine parameter.
Both preservation conditions hold along this line.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile Branch

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
  {n : ℕ} {r : VectorZ ι n}

section

variable {i j : Vertex}

private theorem on_mixed_line {M N : Matrix j.Amb i.Amb E}
    {X : Matrix i.Cod i.Dom E} {X' : Matrix j.Cod j.Dom E}
    {Y Z : Matrix i.Cod i.Dom E} {Y' Z' : Matrix j.Cod j.Dom E}
    (hX : GraphCarries M X X') (hY : GraphCarries M Y Y')
    (kX : GraphCarries N X X') (kZ : GraphCarries N Z Z')
    (hu : M.toBlocks₁₁ + M.toBlocks₁₂ * Y = N.toBlocks₁₁ + N.toBlocks₁₂ * Z)
    (hb : M.toBlocks₁₂ = N.toBlocks₁₂) (hd : M.toBlocks₂₂ = N.toBlocks₂₂)
    (t : E) :
    GraphCarries (line M N t) X X' ∧ GraphCarries (line M N t) (line Y Z t) (line Y' Z' t) := by
  have e₁₁ : (line M N t).toBlocks₁₁ = line M.toBlocks₁₁ N.toBlocks₁₁ t := rfl
  have e₂₁ : (line M N t).toBlocks₂₁ = line M.toBlocks₂₁ N.toBlocks₂₁ t := rfl
  have e₁₂ : (line M N t).toBlocks₁₂ = N.toBlocks₁₂ := by
    change line M.toBlocks₁₂ N.toBlocks₁₂ t = _
    rw [line, hb, sub_self, smul_zero, add_zero]
  have e₂₂ : (line M N t).toBlocks₂₂ = N.toBlocks₂₂ := by
    change line M.toBlocks₂₂ N.toBlocks₂₂ t = _
    rw [line, hd, sub_self, smul_zero, add_zero]
  rw [graphCarries_iff, hb, hd] at hX hY
  rw [graphCarries_iff] at kX kZ
  rw [hb] at hu
  simp only [graphCarries_iff, e₁₁, e₂₁, e₁₂, e₂₂]
  constructor
  · have h : line (M.toBlocks₂₁ + N.toBlocks₂₂ * X)
        (N.toBlocks₂₁ + N.toBlocks₂₂ * X) t =
        line (X' * (M.toBlocks₁₁ + N.toBlocks₁₂ * X))
          (X' * (N.toBlocks₁₁ + N.toBlocks₁₂ * X)) t := by rw [hX, kX]
    simp only [line, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul] at h ⊢
    convert h using 1 <;> module
  · rw [hu] at hY
    have h : line M.toBlocks₁₁ N.toBlocks₁₁ t + N.toBlocks₁₂ * line Y Z t =
        N.toBlocks₁₁ + N.toBlocks₁₂ * Z := by
      have e : line M.toBlocks₁₁ N.toBlocks₁₁ t + N.toBlocks₁₂ * line Y Z t =
          line (M.toBlocks₁₁ + N.toBlocks₁₂ * Y) (N.toBlocks₁₁ + N.toBlocks₁₂ * Z) t := by
        simp only [line, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul]
        module
      rw [e, hu, line, sub_self, smul_zero, add_zero]
    rw [h]
    have e : line M.toBlocks₂₁ N.toBlocks₂₁ t + N.toBlocks₂₂ * line Y Z t =
        line (M.toBlocks₂₁ + N.toBlocks₂₂ * Y) (N.toBlocks₂₁ + N.toBlocks₂₂ * Z) t := by
      simp only [line, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul]
      module
    rw [e, hY, kZ, line, line, Matrix.add_mul, Matrix.smul_mul, Matrix.sub_mul]

end

namespace PacketChart

variable (g : PacketChart K r) {ar ar' : ι → Arrows n L}

def blend {J : Type} (f : L →ₐ[K] E) (t : E) (x y : J → L) : J → E :=
  line (f ∘ x) (f ∘ y) t

theorem pair_line (f : L →ₐ[K] E) (t : E) (X Y Z : g.Graphs L)
    (hx : preserved ar (g.packet X)) (hy : preserved ar (g.packet Y))
    (kx : preserved ar' (g.packet X)) (kz : preserved ar' (g.packet Z))
    (eq : g.mixedTuple (g.parameters X ar) (g.parameters Y ar) =
      g.mixedTuple (g.parameters X ar') (g.parameters Z ar')) :
    let a := unpack (blend f t (entries ar) (entries ar'))
    let U : g.Graphs E := fun v => (X v).map f
    let V : g.Graphs E := fun v => line ((Y v).map f) ((Z v).map f) t
    preserved a (g.packet U) ∧ preserved a (g.packet V) := by
  intro a U V
  unfold preserved
  rw [← forall_and]
  intro b
  let i := g.gauge (armSource b)
  let j := g.gauge (armTarget b)
  let M := i.arrow j (matrixOf ar b)
  let N := i.arrow j (matrixOf ar' b)
  have hb : M.toBlocks₁₂ = N.toBlocks₁₂ :=
    Matrix.ext fun x y => congrFun eq (.inr ⟨b, .inr (.inr (x,y))⟩)
  have hw : M.toBlocks₂₂ - X (armTarget b) * M.toBlocks₁₂ =
      N.toBlocks₂₂ - X (armTarget b) * N.toBlocks₁₂ :=
    Matrix.ext fun x y => congrFun eq (.inr ⟨b, .inr (.inl (x,y))⟩)
  rw [hb] at hw
  have hd := sub_left_injective hw
  have hu : M.toBlocks₁₁ + M.toBlocks₁₂ * Y (armSource b) =
      N.toBlocks₁₁ + N.toBlocks₁₂ * Z (armSource b) :=
    Matrix.ext fun x y => congrFun eq (.inr ⟨b, .inl (x,y)⟩)
  have e : i.arrow j (matrixOf a b) = line (M.map f) (N.map f) t := by
    have ea : matrixOf a b =
        line ((matrixOf ar b).map f) ((matrixOf ar' b).map f) t :=
      Matrix.ext fun x y => congrFun (entries_unpack (blend f t (entries ar) (entries ar')))
        ⟨b,x,y⟩
    rw [ea, show M = _ from rfl, show N = _ from rfl, ← Gauge.arrow_map, ← Gauge.arrow_map]
    simp only [Gauge.arrow, line, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.add_mul,
      Matrix.sub_mul, Matrix.smul_mul]
  change Carries (matrixOf a b) (i.plane (U _)) (j.plane (U _)) ∧
    Carries (matrixOf a b) (i.plane (V _)) (j.plane (V _))
  rw [i.carries_iff, i.carries_iff, e]
  apply on_mixed_line
    (((i.carries_iff j _ _ _).mp (hx b)).map f.toRingHom)
    (((i.carries_iff j _ _ _).mp (hy b)).map f.toRingHom)
    (((i.carries_iff j _ _ _).mp (kx b)).map f.toRingHom)
    (((i.carries_iff j _ _ _).mp (kz b)).map f.toRingHom)
  · have h := congrArg (fun A => Matrix.map A f) hu
    simp only [Matrix.map_add _ (map_add f), Matrix.map_mul] at h
    exact h
  · exact congrArg (fun A => Matrix.map A f) hb
  exact congrArg (fun A => Matrix.map A f) hd

end PacketChart

end ThreePlane.Exchange
