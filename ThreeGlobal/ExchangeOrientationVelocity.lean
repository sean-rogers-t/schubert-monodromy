module

public import ThreeGlobal.ExchangeOrientationTransfer
public import ThreeGlobal.ExchangeExampleData
public import ThreeGlobal.BranchSplitFrame

/-!
# The directions in the free pointed chart

Freeze the graph and one diagonal family. Differentiating the
intertwining identity shows that the resulting velocity kills the
marked subspace or lands in it, respectively.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Block.Chart

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Affine MvPolynomial
open ThreePlane.Cover Branch PacketChart

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {d : ArmVertex ι n → ℕ} {r : VectorZ ι n} (g : Chart K d r)
    {x : g.Slot → L}

private theorem rate_mul {I J T : Type} [Fintype J]
    (δ : Derivation K L L) (A : Matrix I J L) (B : Matrix J T L) :
    (A * B).map δ = A.map δ * B + A * B.map δ := by
  ext a b
  simp only [Matrix.map_apply,Matrix.mul_apply,Matrix.add_apply,map_sum,
    Derivation.leibniz,smul_eq_mul,Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

/-- Slots other than the graph parameters and the indicated family. -/
def discard (w : Bool) : Set g.Slot :=
  {i | (∀ j, Sum.inl j ≠ i) ∧ ∀ k, g.pick w k ≠ i}

variable [Fintype ι] [CharZero K]

theorem velocity (hi : AlgebraicIndependent K x)
    {i : g.Slot} {w : Bool} (test : i ∈ g.discard w) :
    ∃ δ : Derivation K L L,
      (∀ k, aeval x (pderiv i (g.polynomials k)) = δ (values (g.outer x) k)) ∧
      (∀ v, (g.incl x v).map δ = 0 ∧ (g.project x v).map δ = 0) ∧
      ∀ b, (g.family x w b).map δ = 0 := by
  classical
  obtain ⟨δ,h⟩ := Four.Data.independent_iff.mp hi (Pi.single i 1)
  refine ⟨δ,?_,?_,?_⟩
  · intro k
    have e : aeval x (g.polynomials k) = values (g.outer x) k := congrFun (g.eval_outer x) k
    rw [← e,chain_for_entries]
    rw [Finset.sum_eq_single i]
    · simp [h]
    · intro j _ ne
      rw [h,Pi.single_eq_of_ne ne,mul_zero]
    simp
  · intro v
    have col : (graphColumns (g.gr x v)).map δ = 0 := by
      ext (a|a) b
      · simp [graphColumns,Matrix.one_apply,apply_ite δ]
      exact (h _).trans (Pi.single_eq_of_ne (test.1 _) _)
    have row : (graphRows (g.gr x v)).map δ = 0 := by
      ext a (b|b)
      · change δ (-x _) = 0
        rw [map_neg,h,Pi.single_eq_of_ne (test.1 _),neg_zero]
      simp [graphRows,Matrix.one_apply,apply_ite δ]
    have front : ((g.gauge v).toChart L).map δ = 0 := by
      ext a b
      exact δ.map_algebraMap _
    have back : ((g.gauge v).ofChart L).map δ = 0 := by
      ext a b
      exact δ.map_algebraMap _
    simp only [incl,project,← submatrix_map,rate_mul,col,row,front,back,Matrix.zero_mul,
      Matrix.mul_zero,add_zero,submatrix_zero]
    exact ⟨rfl,rfl⟩
  intro b
  ext j k
  exact (h _).trans (Pi.single_eq_of_ne (test.2 ⟨b,j,k⟩) _)

theorem velocity_inside (hi : AlgebraicIndependent K x) {i : g.Slot}
    (test : i ∈ g.discard true) :
    ∃ Y : Family d L, (∀ k, values Y k = aeval x (pderiv i (g.polynomials k))) ∧
      ∀ b z, z ∈ (g.gauge (armSource b)).plane (g.gr x (armSource b)) → Y b *ᵥ z = 0 := by
  obtain ⟨δ,h,e,f⟩ := g.velocity hi test
  refine ⟨fun b => (g.outer x b).map δ,fun k => (h k).symm,?_⟩
  intro b z hz
  rw [← g.incl_range] at hz
  obtain ⟨t,rfl⟩ := hz
  have k := congrArg (fun m => Matrix.map m δ) (g.incl_move x b)
  simp only [rate_mul,(e _).1,f,Matrix.zero_mul,Matrix.mul_zero,add_zero] at k
  rw [mulVecLin_apply,Matrix.mulVec_mulVec,k,Matrix.zero_mulVec]

theorem velocity_outside (hi : AlgebraicIndependent K x) {i : g.Slot}
    (test : i ∈ g.discard false) :
    ∃ Y : Family d L, (∀ k, values Y k = aeval x (pderiv i (g.polynomials k))) ∧
      ∀ b z, Y b *ᵥ z ∈ (g.gauge (armTarget b)).plane (g.gr x (armTarget b)) := by
  obtain ⟨δ,h,e,f⟩ := g.velocity hi test
  refine ⟨fun b => (g.outer x b).map δ,fun k => (h k).symm,?_⟩
  intro b z
  have k := congrArg (fun m => Matrix.map m δ) (g.project_move x b)
  simp only [rate_mul,(e _).2,f,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add] at k
  rw [← g.project_kernel,LinearMap.mem_ker,mulVecLin_apply,Matrix.mulVec_mulVec,k,Matrix.zero_mulVec]

end ThreePlane.Exchange.Block.Chart
