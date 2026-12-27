module

public import ThreeGlobal.ExchangeOrientationWindow
public import ThreeGlobal.ExchangeObserveScale
import all ThreeGlobal.ExchangeOrientationVelocity

/-!
# Derivations keeping a marked projector fixed

At a free pointed chart any motion preserving the mark comes from a
derivation fixing a chosen projector onto it. The graph coordinates
stay fixed while the three free arrow blocks change.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Block.Chart

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Affine Obstruction

variable {K L ι : Type} [Field K] [Field L] [Algebra K L]
    {n : ℕ} {d : ArmVertex ι n → ℕ} {r : VectorZ ι n}
    (a : Chart K d r) {x y : a.Slot → L} {I : Subspaces d L}

private theorem outer_rate (D : Derivation K L L)
    (h : ∀ v, (a.gr x v).map D = 0) (k : a.gr x = a.gr y)
    (w : ∀ j, D (x (.inr j)) = y (.inr j)) (b : ArmArrow ι n) :
    (a.outer x b).map D = a.outer y b := by
  have u : (a.parts x b).U.map D = (a.parts y b).U :=
    Matrix.ext fun i j => w ⟨b,.inl (i,j)⟩
  have q : (a.parts x b).W.map D = (a.parts y b).W :=
    Matrix.ext fun i j => w ⟨b,.inr (.inl (i,j))⟩
  have z : (a.parts x b).B.map D = (a.parts y b).B :=
    Matrix.ext fun i j => w ⟨b,.inr (.inr (i,j))⟩
  have front : ((a.gauge (armSource b)).toChart L).map D = 0 :=
    Matrix.ext fun _ _ => D.map_algebraMap _
  have back : ((a.gauge (armTarget b)).ofChart L).map D = 0 :=
    Matrix.ext fun _ _ => D.map_algebraMap _
  simp only [outer,Gauge.unarrow,rate_mul,front,back,Matrix.zero_mul,Matrix.mul_zero,
    zero_add,add_zero,PacketChart.assemble,fromBlocks_map,Matrix.map_sub _ (map_sub D),
    Matrix.map_add _ (map_add D),u,q,z,h]
  rw [k]

private theorem frozen (D : Derivation K L L)
    (h : ∀ j, D (x (.inl j)) = 0) (v : ArmVertex ι n) :
    (a.incl x v * a.retract v).map D = 0 := by
  have col : (graphColumns (a.gr x v)).map D = 0 := by
    ext (i|i) j
    · simp [graphColumns,Matrix.one_apply,apply_ite D]
    exact h _
  have row :
      (fromCols (1 : Matrix (a.Dom v) (a.Dom v) L)
        (0 : Matrix (a.Dom v) (a.Cod v) L)).map D = 0 := by
    ext i (j|j) <;> simp [Matrix.one_apply,apply_ite D]
  have front : ((a.gauge v).toChart L).map D = 0 := Matrix.ext fun _ _ => D.map_algebraMap _
  have back : ((a.gauge v).ofChart L).map D = 0 := Matrix.ext fun _ _ => D.map_algebraMap _
  have li : (a.incl x v).map D = 0 := by
    simp only [incl,← submatrix_map,rate_mul,col,back,Matrix.zero_mul,Matrix.mul_zero,
      add_zero,submatrix_zero]
    rfl
  have rt : (a.retract (L := L) v).map D = 0 := by
    simp only [retract,← submatrix_map,rate_mul,row,front,Matrix.zero_mul,Matrix.mul_zero,
      add_zero,submatrix_zero]
    rfl
  rw [rate_mul,li,rt,Matrix.zero_mul,Matrix.mul_zero,add_zero]

theorem prescribe_kept [Fintype ι] [CharZero K] (hi : AlgebraicIndependent K x)
    (ha : ∀ v, (a.gauge v).plane (a.gr x v) = I v) :
    ∃ U : VertexMaps d d L, Projection ⊥ I U ∧
      ∀ V : Family d L, keeps V I →
        ∃ D : Derivation K L L, (∀ b, (a.outer x b).map D = V b) ∧
          ∀ v, (U v).map D = 0 := by
  let U := fun v => a.incl x v * a.retract v
  have land (v t) : U v *ᵥ t ∈ I v := by
    rw [← ha,← a.incl_range]
    refine ⟨a.retract v *ᵥ t,?_⟩
    rw [mulVecLin_apply,Matrix.mulVec_mulVec]
  have fix (v t) (ht : t ∈ I v) : U v *ᵥ t = t := by
    rw [← ha,← a.incl_range] at ht
    obtain ⟨u,rfl⟩ := ht
    rw [mulVecLin_apply,Matrix.mulVec_mulVec,show U v = _ from rfl,
      Matrix.mul_assoc,a.retract_incl,Matrix.mul_one]
  refine ⟨U,⟨⟨fun v t ht => ?_,land⟩,fun v t => fix v _ (land v t),fun v t ht => ?_⟩,?_⟩
  · rw [show t = 0 from ht,Matrix.mulVec_zero]
  · rw [fix _ _ ht,sub_self]
    exact Submodule.zero_mem _
  intro V hV
  let y := a.fill (a.gr x) V
  obtain ⟨D,hD⟩ := Four.Data.independent_iff.mp hi
    (Sum.elim 0 (y ∘ Sum.inr))
  refine ⟨D,fun b => ?_,a.frozen D (fun j => hD (.inl j))⟩
  have g : ∀ v, (a.gr x v).map D = 0 :=
    fun v => Matrix.ext fun i j => hD (.inl ⟨v,i,j⟩)
  exact (a.outer_rate D g (y := y) rfl (fun j => hD (.inr j)) b).trans
    (congrFun (a.outer_fill hV ha) b)

end ThreePlane.Exchange.Block.Chart
