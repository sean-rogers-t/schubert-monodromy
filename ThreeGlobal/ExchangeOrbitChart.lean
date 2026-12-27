module

public import ThreeGlobal.ExchangeOrbitField
public import ThreeGlobal.ExchangeRank
public import ThreeGlobal.PairBlocksChoice
public import ThreeBridge.Action

/-!
# Rational parameters for subrepresentations of arbitrary rank

Choose a constant graph chart at every vertex. A preserved packet
is specified by its graph matrices and the three free blocks on each
arrow, in bases adapted to the graphs. The number of parameters exceeds
the number of arrow entries by exactly the Euler pairing.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Frame

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
    {n : ℕ} {r : VectorZ ι n}

/-- A fixed system of vertex charts with changes of basis over K. -/
structure PacketChart (K : Type) [Field K] (r : VectorZ ι n) where
  gauge : ∀ v : ArmVertex ι n, Gauge K (armDim v) (r v).toNat

namespace PacketChart

variable (g : PacketChart K r)

abbrev Dom (v : ArmVertex ι n) := (g.gauge v).vertex.Dom
abbrev Cod (v : ArmVertex ι n) := (g.gauge v).vertex.Cod
abbrev Graphs (L : Type) := ∀ v : ArmVertex ι n, Matrix (g.Cod v) (g.Dom v) L

def packet (X : g.Graphs L) : Packet ι n L := fun v => (g.gauge v).plane (X v)

private theorem good_of_rank {U : Submodule L (Fin n → L)} {k : ℕ} (h : finrank L U = k) :
    Good k U := by
  let e := (finBasisOfFinrankEq L U h).equivFun.symm
  let f := U.subtype.comp e.toLinearMap
  have hi : Function.Injective f := U.subtype_injective.comp e.injective
  obtain ⟨d, hd⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨f.toMatrix', d.toMatrix', ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hd, LinearMap.toMatrix'_id]
  rw [LinearMap.mulVecLin_toMatrix']
  exact (LinearMap.range_comp_of_range_eq_top U.subtype e.range).trans U.range_subtype

/-- Two packets of the same ranks admit a common system of charts. -/
theorem common (K : Type) [Field K] [Infinite K] [Algebra K L] {H P : Packet ι n L}
    (hr : rk H = r) (pr : rk P = r) :
    ∃ (g : PacketChart K r) (X Y : g.Graphs L), g.packet X = H ∧ g.packet Y = P := by
  have hH (v : ArmVertex ι n) : Good (r v).toNat (H v) := by
    apply good_of_rank
    rw [← hr, rk, Int.toNat_natCast]
  have hP (v : ArmVertex ι n) : Good (r v).toNat (P v) := by
    apply good_of_rank
    rw [← pr, rk, Int.toNat_natCast]
  choose a ha using fun v => exists_gauge K (H v) (P v) (hH v) (hP v)
  let p := fun v => Classical.choice (ha v)
  exact ⟨⟨a⟩, fun v => (p v).patch.X, fun v => (p v).patch.X + (p v).patch.Y,
    funext fun v => (p v).left, funext fun v => (p v).right⟩

/-- One coordinate for each parameter in the graph and arrow blocks. -/
abbrev Slot :=
  (Σ v : ArmVertex ι n, g.Cod v × g.Dom v) ⊕
  (Σ b : ArmArrow ι n, (g.Dom (armTarget b) × g.Dom (armSource b)) ⊕
    (g.Cod (armTarget b) × g.Cod (armSource b)) ⊕
    (g.Dom (armTarget b) × g.Cod (armSource b)))

private theorem card_vertex (v : ArmVertex ι n) :
    Fintype.card (g.Dom v) + Fintype.card (g.Cod v) = armDim v := by
  let a := g.gauge v
  have h := (Matrix.rank_mul_le_right a.front a.back).trans
    (Matrix.rank_le_card_height a.back)
  have k := (Matrix.rank_mul_le_right a.back a.front).trans
    (Matrix.rank_le_card_height a.front)
  rw [a.fb, Matrix.rank_one, Fintype.card_fin] at h
  rw [a.bf, Matrix.rank_one, Fintype.card_fin] at k
  have he := le_antisymm h k
  rw [Fintype.card_sum] at he
  exact he

theorem card_slot [Fintype ι] (hr : 0 ≤ r) :
    (Nat.card g.Slot : ℤ) = Nat.card (Entry ι n) + euler r (dims ι n - r) := by
  classical
  have hd (v : ArmVertex ι n) : (Fintype.card (g.Dom v) : ℤ) = r v := by
    rw [show Fintype.card (g.Dom v) = (r v).toNat from (g.gauge v).size,
      Int.toNat_of_nonneg (hr v)]
  have hc (v : ArmVertex ι n) : (Fintype.card (g.Cod v) : ℤ) = (dims ι n - r) v := by
    have h := g.card_vertex v
    have h' := hd v
    rw [Pi.sub_apply, dims]
    omega
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  simp only [Slot, Entry, Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, euler]
  simp only [Fintype.card_sum, Nat.cast_add] at hd hc
  simp only [hd, hc]
  have h (b : ArmArrow ι n) :
      r (armTarget b) * r (armSource b) +
      ((dims ι n - r) (armTarget b) * (dims ι n - r) (armSource b) +
        r (armTarget b) * (dims ι n - r) (armSource b)) =
      (armDim (armTarget b) : ℤ) * armDim (armSource b) -
        r (armSource b) * (dims ι n - r) (armTarget b) := by
    simp only [Pi.sub_apply, dims]
    ring
  simp only [h, Finset.sum_sub_distrib, mul_comm ((dims ι n - r) _) (r _)]
  abel

section Blocks

variable {i j : Vertex}

/-- The restriction, quotient and extension blocks of a matrix in the two graph bases. -/
def split (X : Matrix i.Cod i.Dom L) (Y : Matrix j.Cod j.Dom L) (M : Matrix j.Amb i.Amb L) :
    Blocks i j L where
  B := M.toBlocks₁₂
  U := M.toBlocks₁₁ + M.toBlocks₁₂ * X
  W := M.toBlocks₂₂ - Y * M.toBlocks₁₂

def glue (X : Matrix i.Cod i.Dom L) (Y : Matrix j.Cod j.Dom L) (u : Blocks i j L) :
    Matrix j.Amb i.Amb L :=
  let D := u.W + Y * u.B
  fromBlocks (u.U - u.B * X) u.B (Y * u.U - D * X) D

theorem glue_split (X : Matrix i.Cod i.Dom L) (Y : Matrix j.Cod j.Dom L)
    (M : Matrix j.Amb i.Amb L) (h : GraphCarries M X Y) :
    glue X Y (split X Y M) = M := by
  rw [graphCarries_iff] at h
  simp only [glue, split, sub_add_cancel, add_sub_cancel_right, ← h, fromBlocks_toBlocks]

theorem glue_map (X : Matrix i.Cod i.Dom L) (Y : Matrix j.Cod j.Dom L)
    (u : Blocks i j L) (f : L →ₐ[K] E) :
    (glue X Y u).map f = glue (X.map f) (Y.map f) (u.map f.toRingHom) := by
  simp only [glue, fromBlocks_map, Matrix.map_sub _ (map_sub f),
    Matrix.map_add _ (map_add f), Matrix.map_mul]
  rfl

end Blocks

/-- Compute the three free arrow blocks of a given packet. -/
def blocks (X : g.Graphs L) (ar : ι → Arrows n L) (b : ArmArrow ι n) :
    Blocks (g.gauge (armSource b)).vertex (g.gauge (armTarget b)).vertex L :=
  split (X (armSource b)) (X (armTarget b))
    ((g.gauge (armSource b)).arrow (g.gauge (armTarget b)) (matrixOf ar b))

def parameters (X : g.Graphs L) (ar : ι → Arrows n L) : g.Slot → L
  | .inl ⟨v, i, j⟩ => X v i j
  | .inr ⟨b, .inl (i, j)⟩ => (g.blocks X ar b).U i j
  | .inr ⟨b, .inr (.inl (i, j))⟩ => (g.blocks X ar b).W i j
  | .inr ⟨b, .inr (.inr (i, j))⟩ => (g.blocks X ar b).B i j

def graphs (x : g.Slot → L) : g.Graphs L :=
  fun v => Matrix.of fun i j => x (.inl ⟨v, i, j⟩)

def freeBlocks (x : g.Slot → L) (b : ArmArrow ι n) :
    Blocks (g.gauge (armSource b)).vertex (g.gauge (armTarget b)).vertex L where
  U := Matrix.of fun i j => x (.inr ⟨b, .inl (i, j)⟩)
  W := Matrix.of fun i j => x (.inr ⟨b, .inr (.inl (i, j))⟩)
  B := Matrix.of fun i j => x (.inr ⟨b, .inr (.inr (i, j))⟩)

def recover (x : g.Slot → L) : Entry ι n → L :=
  fun t => (g.gauge (armSource t.1)).unarrow (g.gauge (armTarget t.1))
    (glue (g.graphs x (armSource t.1)) (g.graphs x (armTarget t.1))
      (g.freeBlocks x t.1)) t.2.1 t.2.2

theorem recover_map (x : g.Slot → L) (f : L →ₐ[K] E) :
    g.recover (f ∘ x) = f ∘ g.recover x := by
  funext t
  let b := t.1
  let M := glue (g.graphs x (armSource b)) (g.graphs x (armTarget b)) (g.freeBlocks x b)
  change _ = (((g.gauge (armSource b)).unarrow (g.gauge (armTarget b)) M).map f) t.2.1 t.2.2
  unfold M
  rw [← Gauge.unarrow_map, glue_map]
  rfl

theorem recover_parameters {X : g.Graphs L} {ar : ι → Arrows n L}
    (h : preserved ar (g.packet X)) :
    g.recover (g.parameters X ar) = entries ar := by
  funext t
  let b := t.1
  let u := g.gauge (armSource b)
  let v := g.gauge (armTarget b)
  have hc := (u.carries_iff v (matrixOf ar b) (X (armSource b)) (X (armTarget b))).mp (h b)
  have he := glue_split _ _ _ hc
  change u.unarrow v (glue (X (armSource b)) (X (armTarget b))
    (split (X (armSource b)) (X (armTarget b)) (u.arrow v (matrixOf ar b))))
      t.2.1 t.2.2 = _
  rw [he, Gauge.unarrow_arrow]
  rfl

/-- In the balanced case, each packet has free graph and arrow parameters.
This includes independence of the two diagonal representations. -/
theorem generic_parameters [Fintype ι] {X : g.Graphs L} {ar : ι → Arrows n L}
    (hi : AlgebraicIndependent K (entries ar)) (hr : 0 ≤ r)
    (he : euler r (dims ι n - r) = 0) (h : preserved ar (g.packet X)) :
    AlgebraicIndependent K (g.parameters X ar) ∧
    ∀ i, IsAlgebraic (Algebra.adjoin K (Set.range (entries ar))) (g.parameters X ar i) := by
  apply square_parameters hi
  · have hc := g.card_slot hr
    rw [he, add_zero] at hc
    exact Int.ofNat_injective hc
  intro j
  let x := g.parameters X ar
  let F := IntermediateField.adjoin K (Set.range x)
  have eq : F.val ∘ g.recover (Cover.fieldEntries K x) = entries ar := by
    rw [← g.recover_map]
    exact g.recover_parameters h
  rw [← eq]
  exact (g.recover (Cover.fieldEntries K x) j).property

theorem packet_map (x : g.Slot → L) (σ : L ≃ₐ[K] L) (v : ArmVertex ι n) :
    conjugatePlane σ (g.packet (g.graphs x) v) = g.packet (g.graphs (σ ∘ x)) v := by
  rw [conjugatePlane_eq_fieldImage]
  exact ((g.gauge v).plane_map (g.graphs x v) σ.toAlgHom).symm

theorem packet_parameters (X : g.Graphs L) (ar : ι → Arrows n L) :
    g.packet (g.graphs (g.parameters X ar)) = g.packet X := rfl

end PacketChart

end ThreePlane.Exchange
