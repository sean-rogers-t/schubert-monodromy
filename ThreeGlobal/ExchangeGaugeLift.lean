module

public import ThreeGlobal.ExchangeGaugeRates

/-!
# Simultaneous control of rates in two pointed charts

We prescribe the slots of the two charts and the two free extension
corners. The relative graph is held constant. The remaining free
corner is unused.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Block.Chart

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch Obstruction Matrix

variable {K L I J T ι : Type} [Field K] [Field L] [Algebra K L]
    {n : ℕ} {r t : VectorZ ι n} {d f : ArmVertex ι n → ℕ}
    {a : Chart K d r} {c : Chart K f t} {x : a.Slot → L} {y : c.Slot → L}
    {B : ArrowMaps f d L} {F : VertexMaps (c.size true) (a.size false) L}

theorem Flexible.lift (h : a.Flexible c x y B F)
    (u : a.Slot → L) (v : c.Slot → L)
    (hu : ∀ i, u (a.pick true i) = 0) (hv : ∀ i, v (c.pick false i) = 0)
    (R : ArrowMaps (c.size true) (a.size true) L)
    (S : ArrowMaps (c.size false) (a.size false) L) :
    ∃ δ : Derivation K L L, (∀ i, δ (x i) = u i) ∧ (∀ i, δ (y i) = v i) ∧
      (∀ w, (F w).map δ = 0) ∧
      (∀ e, (a.retract (armTarget e) * B e * c.incl y (armSource e)).map δ = R e) ∧
      (∀ e, (a.project x (armTarget e) * B e * c.push (armSource e)).map δ = S e) := by
  let w : a.PairSlot c → L :=
    Sum.elim (Sum.elim u v) (Sum.elim 0 (Sum.elim (fun i => R i.1 i.2.1 i.2.2)
      (Sum.elim (fun i => S i.1 i.2.1 i.2.2) 0)))
  obtain ⟨δ,k⟩ := h w hu hv
  refine ⟨δ,fun i => k (.inl (.inl i)),fun i => k (.inl (.inr i)),?_,?_,?_⟩
  · intro v
    ext i j
    exact k (.inr (.inl ⟨v,i,j⟩))
  · intro e
    ext i j
    exact k (.inr (.inr (.inl ⟨e,i,j⟩)))
  intro e
  ext i j
  exact k (.inr (.inr (.inr (.inl ⟨e,i,j⟩))))

theorem rate_product [Fintype J] (δ : Derivation K L L) (A : Matrix I J L)
    (B : Matrix J T L) : (A * B).map δ = A.map δ * B + A * B.map δ := by
  ext a b
  simp only [Matrix.map_apply,Matrix.mul_apply,Matrix.add_apply,map_sum,
    Derivation.leibniz,smul_eq_mul,Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

open ThreePlane.Affine MvPolynomial PacketChart

theorem fixed_frame {δ : Derivation K L L} (h : ∀ j, δ (x (.inl j)) = 0)
    (v : ArmVertex ι n) :
    (a.incl x v).map δ = 0 ∧ (a.project x v).map δ = 0 ∧
      (a.retract v).map δ = 0 ∧ (a.push v).map δ = 0 := by
  have col : (graphColumns (a.gr x v)).map δ = 0 := by
    ext (i|i) j
    · simp [graphColumns,Matrix.one_apply,apply_ite δ]
    exact h _
  have row : (graphRows (a.gr x v)).map δ = 0 := by
    ext i (j|j)
    · change δ (-x _) = 0
      rw [map_neg,h,neg_zero]
    simp [graphRows,Matrix.one_apply,apply_ite δ]
  have front : ((a.gauge v).toChart L).map δ = 0 := by
    ext i j
    exact δ.map_algebraMap _
  have back : ((a.gauge v).ofChart L).map δ = 0 := by
    ext i j
    exact δ.map_algebraMap _
  have R : (fromCols (1 : Matrix (a.Dom v) (a.Dom v) L)
      (0 : Matrix (a.Dom v) (a.Cod v) L)).map δ = 0 := by
    ext i (j|j) <;> simp [Matrix.one_apply,apply_ite δ]
  have P : (fromRows (0 : Matrix (a.Dom v) (a.Cod v) L)
      (1 : Matrix (a.Cod v) (a.Cod v) L)).map δ = 0 := by
    ext (i|i) j <;> simp [Matrix.one_apply,apply_ite δ]
  simp only [incl,project,retract,push,P,R,← submatrix_map,rate_product,col,row,front,back,Matrix.zero_mul,
    Matrix.mul_zero,add_zero,submatrix_zero]
  exact ⟨rfl,rfl,rfl,rfl⟩

end ThreePlane.Exchange.Block.Chart
