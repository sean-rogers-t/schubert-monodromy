module

public import ThreeGlobal.BranchLabelSegment

/-!
# The two affine paths from the mixed coordinates project to the same arrows
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open ThreePlane.Bridge ThreePlane.Affine ThreePlane.Frame

namespace PacketChart

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R] [Algebra K R]
    [Algebra K L] [Algebra K E] {n : ℕ} {r t : VectorZ ι n}
    {g : PacketChart K r} {h : PacketChart K t}

open Branch MvPolynomial ThreePlane.Cover
variable {ar : ι → Arrows n L}


theorem glue_parallel {i j : Vertex} (M : Matrix j.Amb i.Amb L)
    (X Y : Matrix i.Cod i.Dom L) (P Q : Matrix j.Cod j.Dom L)
    (hx : GraphCarries M X P) (hy : GraphCarries M Y Q) (t : L) :
    glue X P { U := line (split Y Q M).U (split X P M).U t, W := (split X P M).W, B := M.toBlocks₁₂ } =
    glue (line X Y t) (line P Q t)
      { U := (split Y Q M).U, W := line (split X P M).W (split Y Q M).W t, B := M.toBlocks₁₂ } := by
  let U := M.toBlocks₁₁ + M.toBlocks₁₂ * X
  let V := M.toBlocks₁₁ + M.toBlocks₁₂ * Y
  have d : line (M.toBlocks₂₂ - P * M.toBlocks₁₂) (M.toBlocks₂₂ - Q * M.toBlocks₁₂) t +
      line P Q t * M.toBlocks₁₂ = M.toBlocks₂₂ := by
    simp only [line,Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul]
    module
  have a : line V U t - M.toBlocks₁₂ * X = V - M.toBlocks₁₂ * line X Y t := by
    simp only [U,V,line,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul]
    module
  have b : P * line V U t - M.toBlocks₂₂ * X =
      line P Q t * V - M.toBlocks₂₂ * line X Y t := by
    rw [graphCarries_iff] at hx hy
    change _ = P * U at hx
    change _ = Q * V at hy
    simp only [line,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.add_mul,
      Matrix.sub_mul,Matrix.smul_mul,← hx,← hy]
    module
  unfold U V at a b
  simp only [glue,split,sub_add_cancel,d,a,b]

variable (g : PacketChart K r)

theorem mixed_paths (X Y : g.Graphs L) (hx : preserved ar (g.packet X))
    (hy : preserved ar (g.packet Y)) (t : L) :
    let x := g.parameters X ar
    let y := g.parameters Y ar
    let z := g.mixedTuple x y
    g.recover (line z x t) = g.recover (line z y t) := by
  intro x y z
  have same {V : Type} [AddCommGroup V] [Module L V] (u : V) :
      line u u t = u := by rw [line,sub_self,smul_zero,add_zero]
  have l : g.graphs (line z x t) = X := by
    funext v
    exact same (X v)
  have r : g.graphs (line z y t) = fun v => line (X v) (Y v) t := rfl
  funext ⟨b,i,k⟩
  let s := armSource b
  let u := armTarget b
  let M := (g.gauge s).arrow (g.gauge u) (matrixOf ar b)
  have hX : GraphCarries M (X s) (X u) := ((g.gauge s).carries_iff _ _ _ _).mp (hx b)
  have hY : GraphCarries M (Y s) (Y u) := ((g.gauge s).carries_iff _ _ _ _).mp (hy b)
  have a : g.freeBlocks (line z x t) b =
      { U := line (g.blocks Y ar b).U (g.blocks X ar b).U t
        W := (g.blocks X ar b).W
        B := M.toBlocks₁₂ } := by
    apply Blocks.ext
    · exact same M.toBlocks₁₂
    · rfl
    exact same (g.blocks X ar b).W
  have c : g.freeBlocks (line z y t) b =
      { U := (g.blocks Y ar b).U
        W := line (g.blocks X ar b).W (g.blocks Y ar b).W t
        B := M.toBlocks₁₂ } := by
    apply Blocks.ext
    · exact same M.toBlocks₁₂
    · exact same (g.blocks Y ar b).U
    rfl
  simp only [recover,l,r,a,c]
  exact congrArg (fun N => (g.gauge s).unarrow (g.gauge u) N i k)
    (glue_parallel M (X s) (Y s) (X u) (Y u) hX hY t)

/-- A pair distinguished by a relative algebraic function forces a
relation on its mixed coordinates. Relative dimension may be positive. -/
theorem mixed_label [Infinite L] [Fintype ι] (X Y : g.Graphs L)
    (hx : preserved ar (g.packet X)) (hy : preserved ar (g.packet Y))
    (hi : AlgebraicIndependent K (entries ar))
    (ix : AlgebraicIndependent K (g.parameters X ar))
    (iy : AlgebraicIndependent K (g.parameters Y ar))
    (p q : MvPolynomial g.Slot K) (hq : q ≠ 0)
    (a : IsAlgebraic (Algebra.adjoin K (Set.range (entries ar)))
      (aeval (g.parameters X ar) p / aeval (g.parameters X ar) q))
    (b : IsAlgebraic (Algebra.adjoin K (Set.range (entries ar)))
      (aeval (g.parameters Y ar) p / aeval (g.parameters Y ar) q))
    (ne : aeval (g.parameters X ar) p / aeval (g.parameters X ar) q ≠
      aeval (g.parameters Y ar) p / aeval (g.parameters Y ar) q) :
    ¬ AlgebraicIndependent K (g.mixedTuple (g.parameters X ar) (g.parameters Y ar)) := by
  intro h
  apply ne
  apply Residual.segment g.polyRecover ix iy h _ _ p q hq
  · rwa [g.polyRecover_eval,g.recover_parameters hx]
  · rwa [g.polyRecover_eval,g.recover_parameters hy]
  · rwa [g.polyRecover_eval,g.recover_parameters hx]
  intro t
  rw [g.polyRecover_eval,g.polyRecover_eval]
  exact g.mixed_paths X Y hx hy t

end PacketChart

end ThreePlane.Exchange
