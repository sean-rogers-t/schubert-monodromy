module

public import ThreeGlobal.BranchCliqueLift

/-!
# Genericity of the two relative charts from the lift equation
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {a b r t : VectorZ ι n} {d d' : ArmVertex ι n → ℕ}

open Obstruction Block ThreePlane.Affine PacketChart

namespace Block.Chart

variable (g : Chart K d a) (h : Chart K d' b)

variable {E : Type} [Field E] [Algebra K E] (f : L →ₐ[K] E)

private theorem outer_map (x : g.Slot → L) (e) :
    (g.outer x e).map f = g.outer (f ∘ x) e := by
  rw [outer,← Gauge.unarrow_map,outer]
  simp only [PacketChart.assemble,fromBlocks_map,Matrix.map_sub _ (map_sub f),
    Matrix.map_add _ (map_add f),Matrix.map_mul]
  rfl

private theorem incl_map (x : g.Slot → L) (v) :
    (g.incl x v).map f = g.incl (f ∘ x) v := by
  rw [incl,← submatrix_map,Matrix.map_mul,Gauge.ofChart_map,graphColumns,
    fromRows_map,Matrix.map_one _ (map_zero _) (map_one _)]
  rfl

private theorem project_map (x : g.Slot → L) (v) :
    (g.project x v).map f = g.project (f ∘ x) v := by
  rw [project,← submatrix_map,Matrix.map_mul,Gauge.toChart_map,graphRows,
    fromCols_map,Matrix.map_one _ (map_zero _) (map_one _),Matrix.map_neg _ (map_neg _)]
  rfl

private theorem push_map (v) :
    (g.push (L := L) v).map f = g.push v := by
  rw [push,← submatrix_map,Matrix.map_mul,Gauge.ofChart_map,
    fromRows_map,Matrix.map_one _ (map_zero _) (map_one _),Matrix.map_zero _ (map_zero _)]
  rfl

private theorem retract_map (v) :
    (g.retract (L := L) v).map f = g.retract v := by
  rw [retract,← submatrix_map,Matrix.map_mul,Gauge.toChart_map,
    fromCols_map,Matrix.map_one _ (map_zero _) (map_one _),Matrix.map_zero _ (map_zero _)]
  rfl

private theorem rebuild_map (x : g.Slot → L) (y : h.Slot → L)
    (F : VertexMaps (h.size true) (g.size false) L)
    (A : ArrowMaps (h.size true) (g.size true) L)
    (D : ArrowMaps (h.size false) (g.size false) L)
    (C : ArrowMaps (h.size false) (g.size true) L) (e) :
    (g.rebuild h x y F A D C e).map f =
      g.rebuild h (f ∘ x) (f ∘ y) (fun v => (F v).map f) (fun b => (A b).map f)
        (fun b => (D b).map f) (fun b => (C b).map f) e := by
  simp only [rebuild,delta_apply,Matrix.map_mul,Matrix.map_add _ (map_add f),
    Matrix.map_sub _ (map_sub f),incl_map,project_map,push_map,retract_map]
  rfl

theorem pairRecover_map (z : g.PairSlot h → L) :
    f ∘ g.pairRecover h z = g.pairRecover h (f ∘ z) := by
  funext k
  rcases k with ⟨e,i,j⟩|⟨e,i,j⟩|⟨e,i,j⟩
  · exact congrArg (fun M => M i j) (g.outer_map f (fun t => z (.inl (.inl t))) e)
  · exact congrArg (fun M => M i j) (h.outer_map f (fun t => z (.inl (.inr t))) e)
  exact congrArg (fun M => M i j) (g.rebuild_map h f
    (fun t => z (.inl (.inl t))) (fun t => z (.inl (.inr t)))
    (fun v => Matrix.of fun i j => z (.inr (.inl ⟨v,i,j⟩)))
    (fun e => Matrix.of fun i j => z (.inr (.inr (.inl ⟨e,i,j⟩))))
    (fun e => Matrix.of fun i j => z (.inr (.inr (.inr (.inl ⟨e,i,j⟩)))))
    (fun e => Matrix.of fun i j => z (.inr (.inr (.inr (.inr ⟨e,i,j⟩))))) e)

open ThreePlane.Cover

theorem generic_pair [Fintype ι] (x : g.Slot → L) (y : h.Slot → L)
    (B : ArrowMaps d' d L) (F : VertexMaps (h.size true) (g.size false) L)
    (lift : g.LiftEquation h x y B F)
    (free : AlgebraicIndependent K (pairBase (g.outer x) (h.outer y) B))
    (card : Nat.card (g.PairSlot h) = Nat.card (Index d ⊕ Index d' ⊕ ExtensionIndex d d')) :
    AlgebraicIndependent K (g.pairParameters h x y B F) ∧
    ∀ i, IsAlgebraic (Algebra.adjoin K (Set.range (pairBase (g.outer x) (h.outer y) B)))
      (g.pairParameters h x y B F i) := by
  apply square_parameters free card
  intro j
  let z := g.pairParameters h x y B F
  let D := IntermediateField.adjoin K (Set.range z)
  have eq : D.val ∘ g.pairRecover h (fieldEntries K z) = pairBase (g.outer x) (h.outer y) B := by
    rw [g.pairRecover_map]
    exact g.pairRecover_parameters h x y B F lift
  rw [← eq]
  exact (g.pairRecover h (fieldEntries K z) j).property

end Block.Chart

end ThreePlane.Exchange
