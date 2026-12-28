module

public import ThreeGlobal.ExchangeMinimum
public import ThreeGlobal.RealizeSpread

/-! The maximal packet with a prescribed center on the full inward star. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Saturate

open Module Matrix ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

/-- Pull the central space back along each complete path. -/
def hull (ar : ι → Arrows n L) (X : Packet ι n L) : Packet ι n L
  | none => X none
  | some (i,j) => (X none).comap ((ar i).comp j).mulVecLin

theorem hull_at (ar : ι → Arrows n L) (X : Packet ι n L) (b : ArmArrow ι n) :
    hull ar X (armSource b) =
      (hull ar X (armTarget b)).comap (matrixOf ar b).mulVecLin := by
  rcases b with ⟨i,_|j⟩
  · change (X none).comap ((ar i).comp (Fin.last n)).mulVecLin = _
    rw [Arrows.comp_last]
    rfl
  change (X none).comap ((ar i).comp j.castSucc).mulVecLin =
    ((X none).comap ((ar i).comp j.succ).mulVecLin).comap ((ar i).step j).mulVecLin
  rw [Arrows.comp_castSucc,mulVecLin_mul]
  rfl

theorem keep (ar : ι → Arrows n L) (X : Packet ι n L) : preserved ar (hull ar X) := by
  intro b x h
  rw [hull_at] at h
  exact h

theorem larger (h : preserved ar X) : X ≤ hull ar X := by
  rintro (_|⟨i,j⟩)
  · exact le_rfl
  induction j using Fin.reverseInduction with
  | last =>
    intro x hx
    change x ∈ hull ar X (armSource (i,none))
    rw [hull_at]
    exact h (i,none) x hx
  | cast j ih =>
    intro x hx
    change x ∈ hull ar X (armSource (i,some j))
    rw [hull_at]
    exact ih (h (i,some j) x hx)

theorem arrow_inj (h : AlgebraicIndependent K (entries ar)) (b : ArmArrow ι n) :
    Function.Injective (matrixOf ar b).mulVecLin := by
  have le : armDim (armSource b) ≤ armDim (armTarget b) := by
    rcases b with ⟨i,_|j⟩
    · exact le_rfl
    exact Nat.le_succ _
  let f := Fin.castLE le
  let A := (matrixOf ar b).submatrix f id
  have d : A.det ≠ 0 := by
    apply Realize.Spread.det_ne (K := K)
    apply h.comp (fun z : Fin (armDim (armSource b)) × Fin (armDim (armSource b)) =>
      ⟨b,f z.1,z.2⟩)
    rintro ⟨i,j⟩ ⟨u,v⟩ e
    have t : (f i,j) = (f u,v) := eq_of_heq (Sigma.mk.inj e).2
    exact Prod.ext (Fin.castLE_injective _ (Prod.mk.inj t).1) (Prod.mk.inj t).2
  intro x y e
  apply Matrix.mulVec_injective_of_det_ne_zero d
  funext i
  exact congrFun e (f i)

theorem increasing (h : AlgebraicIndependent K (entries ar)) (p : preserved ar X)
    (b : ArmArrow ι n) : rk X (armSource b) ≤ rk X (armTarget b) := by
  have le : (X (armSource b)).map (matrixOf ar b).mulVecLin ≤ X (armTarget b) :=
    Submodule.map_le_iff_le_comap.mpr (p b)
  have e := Submodule.finrank_mono le
  rw [← (Submodule.equivMapOfInjective _ (arrow_inj h b) _).finrank_eq] at e
  exact Int.ofNat_le.mpr e

theorem residual (ar : ι → Arrows n L) (X : Packet ι n L) (b : ArmArrow ι n) :
    (dims ι n - rk (hull ar X)) (armSource b) ≤
      (dims ι n - rk (hull ar X)) (armTarget b) := by
  have e := dim_image (matrixOf ar b).mulVecLin ⊤ (hull ar X (armTarget b))
  rw [finrank_top,finrank_pi,Fintype.card_fin,top_inf_eq,← hull_at] at e
  have h := (hull ar X (armTarget b) ⊔
    (⊤ : Submodule L _).map (matrixOf ar b).mulVecLin).finrank_le
  rw [finrank_pi,Fintype.card_fin] at h
  simp only [Pi.sub_apply,dims,rk]
  omega

end ThreePlane.Compute.LR.Saturate
