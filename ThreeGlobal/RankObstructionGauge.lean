module

public import ThreeGlobal.RankObstructionBase
public import ThreeGlobal.RankObstructionField
import Mathlib.LinearAlgebra.Matrix.MvPolynomial

/-!
# Changes of vertex bases for arbitrary dimension vectors
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

variable {K : Type} [Field K] [Algebra K L]

abbrev Frames (a : ArmVertex ι n → ℕ) (L : Type) [Field L] :=
  ∀ v, GL (Fin (a v)) L

abbrev FrameIndex (a : ArmVertex ι n → ℕ) :=
  Σ v, Fin (a v) × Fin (a v)

def frameValues (g : Frames a L) (i : FrameIndex a) : L := (g i.1).val i.2.1 i.2.2

def rebase (g : Frames a L) (M : Family a L) : Family a L := fun e =>
  (g (armTarget e)).val * M e * ((g (armSource e))⁻¹).val

def twist (σ : L ≃ₐ[K] L) (M : Family a L) : Family a L := fun e => (M e).map σ

def twistFrames (σ : L ≃ₐ[K] L) (g : Frames a L) : Frames a L :=
  fun v => Units.map (σ.mapMatrix.toMonoidHom) (g v)

def General (K : Type) [Field K] [Algebra K L] (M : Family a L) : Prop :=
  ∃ g : Frames a L, AlgebraicIndependent K (values (rebase g M))

def Defined (K : Type) [Field K] [Algebra K L] (M : Family a L) : Prop :=
  ∃ g : Frames a L, ∀ i, values (rebase g M) i ∈ Set.range (algebraMap K L)

theorem rebase_mul (g h : Frames a L) (M : Family a L) :
    rebase (g * h) M = rebase g (rebase h M) := by
  funext e
  simp only [rebase,Pi.mul_apply, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

@[simp] theorem rebase_one (M : Family a L) : rebase 1 M = M := by
  funext e
  simp [rebase]

theorem rebase_intertwines (g : Frames a L) (M : Family a L) :
    Intertwines M (rebase g M) (fun v => (g v).val) := by
  intro e
  rw [rebase, Matrix.mul_assoc _ ((g (armSource e))⁻¹).val, Units.inv_mul, Matrix.mul_one]

theorem rebase_inv_intertwines (g : Frames a L) (M : Family a L) :
    Intertwines (rebase g M) M (fun v => ((g v)⁻¹).val) := by
  intro e
  rw [rebase, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

theorem rebase_onto (g : Frames a L) : Function.Surjective (rebase g) :=
  fun M => ⟨rebase g⁻¹ M, by rw [← rebase_mul, mul_inv_cancel, rebase_one]⟩

theorem twist_rebase (σ : L ≃ₐ[K] L) (g : Frames a L) (M : Family a L) :
    twist σ (rebase g M) = rebase (twistFrames σ g) (twist σ M) := by
  funext e
  rw [twist,rebase,Matrix.map_mul,Matrix.map_mul]
  rfl

theorem twist_trans (σ τ : L ≃ₐ[K] L) (M : Family a L) :
    twist τ (twist σ M) = twist (σ.trans τ) M := rfl

theorem untwist (σ : L ≃ₐ[K] L) (M : Family a L) :
    twist σ.symm (twist σ M) = M := by
  funext e
  ext i j
  exact σ.symm_apply_apply _

theorem defined_of_specialization {M N : Family a L} {g : Frames a L} {σ : L ≃ₐ[K] L}
    (h : ∀ i, values N i ∈ Set.range (algebraMap K L))
    (e : twist σ (rebase g M) = rebase g N) : Defined K M := by
  have fixed : twist σ.symm N = N := by
    funext t
    ext i j
    obtain ⟨z,hz⟩ := h ⟨t,i,j⟩
    change algebraMap K L z = N t i j at hz
    rw [twist,Matrix.map_apply,← hz,σ.symm.commutes]
  have eq := congrArg (twist σ.symm) e
  rw [untwist,twist_rebase,fixed] at eq
  refine ⟨(twistFrames σ.symm g)⁻¹ * g,?_⟩
  rw [rebase_mul,eq,← rebase_mul,inv_mul_cancel,rebase_one]
  exact h

private theorem det_ne {k : ℕ} (A : Matrix (Fin k) (Fin k) L)
    (hi : AlgebraicIndependent K (fun t : Fin k × Fin k => A t.1 t.2)) : A.det ≠ 0 := by
  intro e
  apply det_mvPolynomialX_ne_zero (Fin k) K
  apply hi.eq_zero_of_aeval_eq_zero
  rw [AlgHom.map_det, mvPolynomialX_mapMatrix_aeval,e]

theorem realize_frames {z : FrameIndex a → L} (hi : AlgebraicIndependent K z) :
    ∃ g : Frames a L, frameValues g = z := by
  let B : VertexMaps a a L := fun v => Matrix.of (fun i j => z ⟨v,i,j⟩)
  have inv (v) : (B v).det ≠ 0 :=
    det_ne (K := K) _ (hi.comp (Sigma.mk v) sigma_mk_injective)
  exact ⟨fun v => GeneralLinearGroup.mkOfDetNeZero _ (inv v),rfl⟩

theorem inv_mem (K : Type) [Field K] [Algebra K L] (g : Frames a L) (v i j) :
    ((g v)⁻¹).val i j ∈ Independent.closure K (frameValues g) := by
  let A := Algebra.adjoin K (Set.range (frameValues g))
  let X : Matrix (Fin (a v)) (Fin (a v)) A := Matrix.of (fun k l =>
    ⟨(g v).val k l,Algebra.subset_adjoin ⟨⟨v,k,l⟩,rfl⟩⟩)
  let f := A.val.toRingHom
  have hd : f X.det = (g v).val.det := f.map_det X
  have ha : f (X.adjugate i j) = (g v).val.adjugate i j :=
    congrArg (fun M => M i j) (f.map_adjugate X)
  rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply,
    smul_eq_mul, ← hd, ← ha]
  exact (IsAlgebraic.inv (isAlgebraic_algebraMap (A := L) X.det)).mul
    (isAlgebraic_algebraMap (A := L) (X.adjugate i j))

end ThreePlane.Exchange.Obstruction
