module

public import ThreeGlobal.RankObstructionSimple
import ThreeGlobal.ExchangeExampleData

/-!
# Interpolating two genericity conditions along one affine line
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

open Cardinal

variable {K : Type} [Field K] [Algebra K L]
variable {J : Type} {x y z : J → L}

private theorem eval_line (E : IntermediateField K L) {t : L} {s : E}
    (hx : ∀ i, x i ∈ E) (hy : ∀ i, y i ∈ E) (ht : Transcendental E t)
    (hi : AlgebraicIndependent K (fun i => x i + s.val * y i)) :
    AlgebraicIndependent K (fun i => x i + t * y i) := by
  let u (i : J) : Polynomial E := Polynomial.C ⟨x i,hx i⟩ + Polynomial.X * Polynomial.C ⟨y i,hy i⟩
  let φ := MvPolynomial.aeval (R := K) u
  let τ (r : L) := (Polynomial.aeval (R := E) r).restrictScalars K
  have τeq (r : L) : (τ r).comp φ = MvPolynomial.aeval (R := K) (fun i => x i + r * y i) := by
    ext i
    change Polynomial.aeval r (MvPolynomial.aeval (R := K) u (MvPolynomial.X i)) = _
    rw [MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    simp only [u,map_add,map_mul, Polynomial.aeval_C,Polynomial.aeval_X]
    rfl
  have inj : Function.Injective φ := by
    have f : Function.Injective ((τ s.val).comp φ) := by rw [τeq]; exact hi
    exact fun _ _ h => f (congrArg (τ s.val) h)
  rw [algebraicIndependent_iff_injective_aeval,← τeq]
  exact (show Function.Injective (τ t) from transcendental_iff_injective.mp ht).comp inj

theorem interpolate (big : ℵ₀ ≤ Algebra.trdeg K L) {J T : Type} [Finite J] [Finite T]
    {x : J → L} {u : T → L} (h : AlgebraicIndependent K x) (k : AlgebraicIndependent K u)
    (y : J → L) (v : T → L) :
    ∃ t : L, AlgebraicIndependent K (fun i => x i + t * y i) ∧
      AlgebraicIndependent K (fun i => v i + t * (u i - v i)) := by
  let r := Sum.elim (Sum.elim x y) (Sum.elim u v)
  let E := IntermediateField.adjoin K (Set.range r)
  have mem (i) : r i ∈ E := IntermediateField.subset_adjoin K _ ⟨i,rfl⟩
  obtain ⟨t,ht⟩ := ThreePlane.Moving.exists_transcendental big r
  exact ⟨t,eval_line E (s := 0) (fun i => mem (.inl (.inl i))) (fun i => mem (.inl (.inr i)))
    ht (by simpa using h),eval_line E (s := 1) (fun i => mem (.inr (.inr i)))
    (fun i => E.sub_mem (mem (.inr (.inl i))) (mem (.inr (.inr i)))) ht (by simpa using k)⟩

theorem rigid_general_constant [Fintype ι] [CharZero K] {P : Family b L}
    (hi : AlgebraicIndependent K (values P)) (hd : Defined K P) : Rigid P := by
  classical
  let : Fintype (Index b) := Fintype.ofFinite _
  obtain ⟨g,c⟩ := hd
  intro W
  obtain ⟨D,hD⟩ := Four.Data.independent_iff.mp hi (values W)
  have leibniz {m k r : ℕ} (A : Matrix (Fin m) (Fin k) L) (B : Matrix (Fin k) (Fin r) L) :
      (A * B).map D = A.map D * B + A * B.map D := by
    ext i j
    simp only [Matrix.map_apply,Matrix.mul_apply,Matrix.add_apply,map_sum,D.leibniz,
      smul_eq_mul,Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have d (e) : (P e).map D = W e := Matrix.ext fun i j => hD ⟨e,i,j⟩
  have z (e) : (rebase g P e).map D = 0 := by
    ext i j
    obtain ⟨x,hx⟩ := c ⟨e,i,j⟩
    change algebraMap K L x = rebase g P e i j at hx
    rw [Matrix.map_apply,← hx,D.map_algebraMap,Matrix.zero_apply]
  let X : VertexMaps b b L := fun v => ((g v)⁻¹).val.map D * (g v).val
  refine ⟨X,?_⟩
  funext e
  have eq := congrArg (fun A => A.map D) (rebase_inv_intertwines g P e)
  rw [leibniz,leibniz,z,d,Matrix.mul_zero,add_zero] at eq
  have ht := congrArg (fun A => A * (g (armSource e)).val) eq
  rw [Matrix.mul_assoc, ← rebase_intertwines, Matrix.add_mul,Matrix.mul_assoc (W e),
    Units.inv_mul,Matrix.mul_one,Matrix.mul_assoc (P e)] at ht
  rw [delta_apply]
  unfold X
  rw [Matrix.mul_assoc,ht,add_sub_cancel_right]

end ThreePlane.Exchange.Obstruction
