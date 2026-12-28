module

public import ThreeGlobal.ExchangeLRInsideCuts

/-! Composition along a generic chain with arbitrary weakly increasing dimensions. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Algorithm.Inside

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Compute.LR

variable {ι : Type} {n : ℕ} {d : ArmVertex ι n → ℕ}

abbrev Size (d : ArmVertex ι n → ℕ) (i : ι) (j : Fin (n+1)) := d (some (i,j))

abbrev MatrixC (n k : ℕ) (R : Type) := Matrix (Fin n) (Fin k) R

abbrev step {R : Type} (M : Block.Family d R) (i : ι) (j : Fin n) :
    MatrixC (Size d i j.succ) (Size d i j.castSucc) R := M (i,some j)

abbrev finish {R : Type} (M : Block.Family d R) (i : ι) :
    MatrixC (d none) (Size d i (Fin.last n)) R := M (i,none)

def path (M : Block.Family d ℂ) (i : ι) (j : Fin (n+1)) :
    MatrixC (d none) (Size d i j) ℂ :=
  Fin.reverseInduction (motive := fun t => MatrixC (d none) (Size d i t) ℂ)
    (finish M i) (fun t B => B * step M i t) j

theorem path_last (M : Block.Family d ℂ) (i : ι) :
    path M i (Fin.last n) = finish M i := Fin.reverseInduction_last

theorem path_step (M : Block.Family d ℂ) (i : ι) (j : Fin n) :
    path M i j.castSucc = path M i j.succ * step M i j :=
  Fin.reverseInduction_castSucc j

variable {M : Block.Family d ℂ}

/-- The independent block has injective arrows. -/
theorem injective (inc : Increasing (asInt d)) (free : AlgebraicIndependent ℚ (Block.values M))
    (b : ArmArrow ι n) : Function.Injective (M b).mulVecLin := by
  have le : d (armSource b) ≤ d (armTarget b) := Int.ofNat_le.mp (inc b)
  let f := Fin.castLE le
  let A := (M b).submatrix f id
  have nz : A.det ≠ 0 := by
    apply Realize.Spread.det_ne (K := ℚ)
    apply free.comp (fun z : Fin (d (armSource b)) × Fin (d (armSource b)) =>
      ⟨b,f z.1,z.2⟩)
    rintro ⟨i,j⟩ ⟨u,v⟩ e
    have t : (f i,j) = (f u,v) := eq_of_heq (Sigma.mk.inj e).2
    exact Prod.ext (Fin.castLE_injective _ (Prod.mk.inj t).1) (Prod.mk.inj t).2
  intro x y e
  apply Matrix.mulVec_injective_of_det_ne_zero nz
  funext i
  exact congrFun e (f i)

theorem path_inj (inc : Increasing (asInt d)) (free : AlgebraicIndependent ℚ (Block.values M))
    (i : ι) (j : Fin (n+1)) : Function.Injective (path M i j).mulVecLin := by
  induction j using Fin.reverseInduction with
  | last =>
    rw [path_last]
    exact injective inc free _
  | cast j ih =>
    rw [path_step,Matrix.mulVecLin_mul]
    exact ih.comp (injective inc free _)

def Has (M : Block.Family d ℂ) (z : VectorZ ι n) : Prop :=
  ∃ T : Block.Subspaces d ℂ, Block.keeps M T ∧ Block.ranks T = z

theorem valid_of_has {z : VectorZ ι n}
    (inc : Increasing (asInt d)) (free : AlgebraicIndependent ℚ (Block.values M))
    (h : Has M z) : Valid (asInt d) z := by
  obtain ⟨T,k,rfl⟩ := h
  constructor
  · intro v
    have le := Submodule.finrank_le (T v)
    rw [finrank_pi,Fintype.card_fin] at le
    exact ⟨Int.natCast_nonneg _,Int.ofNat_le.mpr le⟩
  intro b
  have le : (T (armSource b)).map (M b).mulVecLin ≤ T (armTarget b) :=
    Submodule.map_le_iff_le_comap.mpr (k b)
  have e := Submodule.finrank_mono le
  rw [← (Submodule.equivMapOfInjective _ (injective inc free b) _).finrank_eq] at e
  exact Int.ofNat_le.mpr e

def pull (M : Block.Family d ℂ) (H : Slice.Plane (d none)) (i : ι) (j : Fin (n+1)) :
    Submodule ℂ (Fin (Size d i j) → ℂ) := H.comap (path M i j).mulVecLin

theorem pull_step {H : Slice.Plane (d none)} (i : ι) (j : Fin n) :
    (pull M H i j.castSucc).map (step M i j).mulVecLin ≤ pull M H i j.succ := by
  rw [Submodule.map_le_iff_le_comap,pull,pull,path_step,Matrix.mulVecLin_mul]
  exact le_rfl

theorem original_le {T : Block.Subspaces d ℂ} (k : Block.keeps M T)
    (i : ι) (j : Fin (n+1)) : T (some (i,j)) ≤ pull M (T none) i j := by
  induction j using Fin.reverseInduction with
  | last =>
    rw [pull,path_last]
    exact fun x h => k (i,none) x h
  | cast j ih =>
    rw [pull,path_step,Matrix.mulVecLin_mul]
    exact fun x h => ih (k (i,some j) x h)

end ThreePlane.Exchange.Algorithm.Inside
