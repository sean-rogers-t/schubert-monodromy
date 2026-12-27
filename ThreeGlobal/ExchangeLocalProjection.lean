module

public import ThreeGlobal.ExchangeLocalChart
public import ThreeGlobal.ExchangeHom

/-!
# Restriction and quotient matrices in a packet chart

The graph columns identify the first diagonal block with the packet.
Subtracting the graph value from the lower coordinates identifies
the second diagonal block with the quotient.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Frame ThreePlane.Affine

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ} {r : VectorZ ι n}

namespace PacketChart

section Split

variable {i j : Vertex}

/-- Quotient coordinates dual to the graph columns. -/
def graphRows (X : Matrix i.Cod i.Dom L) : Matrix i.Cod i.Amb L := fromCols (-X) 1

private theorem on_graph (X : Matrix i.Cod i.Dom L) (Y : Matrix j.Cod j.Dom L)
    (M : Matrix j.Amb i.Amb L) (h : GraphCarries M X Y) :
    M * graphColumns X = graphColumns Y * (split X Y M).U := by
  conv_lhs => rw [← glue_split X Y M h]
  simp only [glue, graphColumns, fromBlocks_mul_fromRows, fromRows_mul, Matrix.mul_one,
    Matrix.one_mul, sub_add_cancel]

private theorem on_quotient (X : Matrix i.Cod i.Dom L) (Y : Matrix j.Cod j.Dom L)
    (M : Matrix j.Amb i.Amb L) (h : GraphCarries M X Y) :
    graphRows Y * M = (split X Y M).W * graphRows X := by
  conv_lhs => rw [← glue_split X Y M h]
  simp only [glue, graphRows, fromCols_mul_fromBlocks, mul_fromCols, Matrix.one_mul,
    Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_sub, Matrix.add_mul,
    Matrix.mul_assoc]
  congr 1 <;> abel

private theorem graphRows_ker (X : Matrix i.Cod i.Dom L) (x : i.Amb → L) :
    graphRows X *ᵥ x = 0 ↔ x ∈ (graphPlane X).val := by
  have h : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by
    funext t
    cases t <;> rfl
  conv_rhs => rw [h, graph_mem_iff]
  rw [graphRows, fromCols_mulVec, Matrix.neg_mulVec, one_mulVec, neg_add_eq_zero, eq_comm]

end Split

variable (g : PacketChart K r)

abbrev inside (v : ArmVertex ι n) : ℕ := Fintype.card (g.Dom v)
abbrev outside (v : ArmVertex ι n) : ℕ := Fintype.card (g.Cod v)

def inIndex (v : ArmVertex ι n) : Fin (g.inside v) ≃ g.Dom v := (Fintype.equivFin _).symm
def outIndex (v : ArmVertex ι n) : Fin (g.outside v) ≃ g.Cod v := (Fintype.equivFin _).symm

/-- An inclusion with the graph as image. -/
def inc (X : g.Graphs L) (v : ArmVertex ι n) :
    Matrix (Fin (armDim v)) (Fin (g.inside v)) L :=
  ((g.gauge v).ofChart L * graphColumns (X v)).submatrix id (g.inIndex v)

/-- A quotient map with the graph as kernel. -/
def proj (X : g.Graphs L) (v : ArmVertex ι n) :
    Matrix (Fin (g.outside v)) (Fin (armDim v)) L :=
  (graphRows (X v) * (g.gauge v).toChart L).submatrix (g.outIndex v) id

theorem inc_range (X : g.Graphs L) (v : ArmVertex ι n) :
    (g.inc X v).mulVecLin.range = g.packet X v := range_reindex _ _

theorem inc_injective (X : g.Graphs L) (v : ArmVertex ι n) :
    Function.Injective (g.inc X v).mulVecLin := by
  let Z := (g.gauge v).ofChart L * graphColumns (X v)
  let D := fromCols (1 : Matrix (g.Dom v) (g.Dom v) L)
    (0 : Matrix (g.Dom v) (g.Cod v) L) * (g.gauge v).toChart L
  have hd : D * Z = 1 := by
    unfold D Z
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((g.gauge v).toChart L), Gauge.to_of,
      Matrix.one_mul, graphColumns_split]
  have h : D.submatrix (g.inIndex v) id * g.inc X v = 1 := by
    change D.submatrix _ _ * Z.submatrix id (g.inIndex v) = _
    rw [← Matrix.submatrix_mul D Z _ id _ Function.bijective_id, hd, submatrix_one_equiv]
  intro x y he
  have e := congrArg (D.submatrix (g.inIndex v) id).mulVec he
  simpa only [mulVecLin_apply, mulVec_mulVec, h, one_mulVec] using e

theorem proj_kernel (X : g.Graphs L) (v : ArmVertex ι n) :
    (g.proj X v).mulVecLin.ker = g.packet X v := by
  ext x
  rw [LinearMap.mem_ker, mulVecLin_apply, packet, Gauge.mem_plane_iff, ← graphRows_ker,
    mulVec_mulVec]
  let M := graphRows (X v) * (g.gauge v).toChart L
  change M.submatrix (g.outIndex v) id *ᵥ x = 0 ↔ M *ᵥ x = 0
  constructor
  · intro h
    funext i
    obtain ⟨j, rfl⟩ := (g.outIndex v).surjective i
    exact congrFun h j
  · intro h
    exact funext fun i => congrFun h (g.outIndex v i)

def restriction (X : g.Graphs L) (ar : ι → Arrows n L) : Block.Family g.inside L :=
  fun b => (g.blocks X ar b).U.submatrix (g.inIndex (armTarget b)) (g.inIndex (armSource b))

def quotient (X : g.Graphs L) (ar : ι → Arrows n L) : Block.Family g.outside L :=
  fun b => (g.blocks X ar b).W.submatrix (g.outIndex (armTarget b)) (g.outIndex (armSource b))

variable {X : g.Graphs L} {ar : ι → Arrows n L}

theorem restriction_commutes (h : preserved ar (g.packet X)) (b : ArmArrow ι n) :
    matrixOf ar b * g.inc X (armSource b) =
      g.inc X (armTarget b) * g.restriction X ar b := by
  let u := g.gauge (armSource b)
  let v := g.gauge (armTarget b)
  let M := matrixOf ar b
  let A := X (armSource b)
  let B := X (armTarget b)
  have hc := (u.carries_iff v M A B).mp (h b)
  have he : M * (u.ofChart L * graphColumns A) =
      v.ofChart L * graphColumns B * (split A B (u.arrow v M)).U := by
    rw [Matrix.mul_assoc (v.ofChart L), ← on_graph A B _ hc, Gauge.arrow]
    simp only [← Matrix.mul_assoc, Gauge.of_to, Matrix.one_mul]
  unfold inc restriction blocks
  rw [Matrix.submatrix_mul_equiv, ← he]
  exact (Matrix.submatrix_mul M (u.ofChart L * graphColumns A) id id
    (g.inIndex (armSource b)) Function.bijective_id).symm

theorem quotient_commutes (h : preserved ar (g.packet X)) (b : ArmArrow ι n) :
    g.proj X (armTarget b) * matrixOf ar b =
      g.quotient X ar b * g.proj X (armSource b) := by
  let u := g.gauge (armSource b)
  let v := g.gauge (armTarget b)
  let M := matrixOf ar b
  let A := X (armSource b)
  let B := X (armTarget b)
  have hc := (u.carries_iff v M A B).mp (h b)
  have he : graphRows B * v.toChart L * M =
      (split A B (u.arrow v M)).W * (graphRows A * u.toChart L) := by
    rw [← Matrix.mul_assoc, ← on_quotient A B _ hc, Gauge.arrow]
    simp only [Matrix.mul_assoc, Gauge.of_to, Matrix.mul_one]
  unfold proj quotient blocks
  rw [Matrix.submatrix_mul_equiv, ← he]
  exact (Matrix.submatrix_mul (graphRows B * v.toChart L) M (g.outIndex (armTarget b))
    id id Function.bijective_id).symm

theorem rank_inside (X : g.Graphs L) : asInt g.inside = rk (g.packet X) := by
  funext v
  unfold asInt rk
  rw [← g.inc_range, LinearMap.finrank_range_of_inj (g.inc_injective X v),
    finrank_pi, Fintype.card_fin]

theorem rank_outside (X : g.Graphs L) : asInt g.outside = dims ι n - rk (g.packet X) := by
  rw [← g.rank_inside X]
  funext v
  let a := g.gauge v
  have h := (Matrix.rank_mul_le_right a.front a.back).trans
    (Matrix.rank_le_card_height a.back)
  have k := (Matrix.rank_mul_le_right a.back a.front).trans
    (Matrix.rank_le_card_height a.front)
  rw [a.fb, Matrix.rank_one, Fintype.card_fin] at h
  rw [a.bf, Matrix.rank_one, Fintype.card_fin] at k
  have he := le_antisymm h k
  rw [Fintype.card_sum] at he
  change g.inside v + g.outside v = armDim v at he
  change (g.outside v : ℤ) = (armDim v : ℤ) - g.inside v
  omega

theorem fixed_graph (σ : L ≃ₐ[K] L)
    (h : ∀ v, conjugatePlane σ (g.packet X v) = g.packet X v) (v : ArmVertex ι n) :
    (X v).map σ.toAlgHom = X v := by
  apply (g.gauge v).plane_injective L
  rw [Gauge.plane_map]
  exact (conjugatePlane_eq_fieldImage σ _).symm.trans (h v)

theorem fixed_inc (σ : L ≃ₐ[K] L)
    (h : ∀ v, conjugatePlane σ (g.packet X v) = g.packet X v) (v : ArmVertex ι n) :
    (g.inc X v).map σ.toAlgHom = g.inc X v := by
  rw [inc, ← submatrix_map, Matrix.map_mul, Gauge.ofChart_map, graphColumns,
    fromRows_map, Matrix.map_one _ (map_zero _) (map_one _), g.fixed_graph σ h]

theorem fixed_proj (σ : L ≃ₐ[K] L)
    (h : ∀ v, conjugatePlane σ (g.packet X v) = g.packet X v) (v : ArmVertex ι n) :
    (g.proj X v).map σ.toAlgHom = g.proj X v := by
  rw [proj, ← submatrix_map, Matrix.map_mul, Gauge.toChart_map, graphRows,
    fromCols_map, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_neg _ (map_neg _), g.fixed_graph σ h]

theorem fixed_parameters (σ : L ≃ₐ[K] L)
    (ha : ∀ i, σ (entries ar i) = entries ar i)
    (h : ∀ v, conjugatePlane σ (g.packet X v) = g.packet X v) :
    ∀ t, σ (g.parameters X ar t) = g.parameters X ar t := by
  have hb (b : ArmArrow ι n) :
      (g.blocks X ar b).map σ.toAlgHom.toRingHom = g.blocks X ar b := by
    let M := (g.gauge (armSource b)).arrow (g.gauge (armTarget b)) (matrixOf ar b)
    have hm : M.map σ.toAlgHom = M := by
      unfold M
      rw [← Gauge.arrow_map, show (matrixOf ar b).map σ.toAlgHom = matrixOf ar b from
        Matrix.ext fun i j => ha ⟨b,i,j⟩]
    have h₁₁ : M.toBlocks₁₁.map σ.toAlgHom = M.toBlocks₁₁ :=
      congrArg Matrix.toBlocks₁₁ hm
    have h₁₂ : M.toBlocks₁₂.map σ.toAlgHom = M.toBlocks₁₂ :=
      congrArg Matrix.toBlocks₁₂ hm
    have h₂₂ : M.toBlocks₂₂.map σ.toAlgHom = M.toBlocks₂₂ :=
      congrArg Matrix.toBlocks₂₂ hm
    apply Blocks.ext
    · exact h₁₂
    · change (M.toBlocks₁₁ + M.toBlocks₁₂ * X (armSource b)).map σ.toAlgHom = _
      rw [Matrix.map_add _ (map_add _), Matrix.map_mul, h₁₁, h₁₂, g.fixed_graph σ h]
      rfl
    · change (M.toBlocks₂₂ - X (armTarget b) * M.toBlocks₁₂).map σ.toAlgHom = _
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, h₂₂, h₁₂, g.fixed_graph σ h]
      rfl
  rintro (⟨v,i,j⟩ | ⟨b,⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩⟩)
  · exact congrArg (fun M => M i j) (g.fixed_graph σ h v)
  · exact congrArg (fun a => a.U i j) (hb b)
  · exact congrArg (fun a => a.W i j) (hb b)
  · exact congrArg (fun a => a.B i j) (hb b)

end PacketChart

end ThreePlane.Exchange
