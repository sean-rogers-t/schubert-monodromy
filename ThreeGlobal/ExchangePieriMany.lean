module

public import ThreeGlobal.ExchangePieriQuadratic
public import ThreeGlobal.ExchangePieriCoordinates
public import ThreeGlobal.ExchangePieriTransfer

/-!
# The strict two-plane problem has multiple sheets

When at least four normalized weights are positive and every
weight is strictly less than half the sum, the construction
gives two distinct solutions for one tuple of independent flags.
No assumption about characteristic-zero constants beyond the
usual one is needed.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.Pieri.Double.Four

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Profile.Tile ThreePlane.Duality
open Module Matrix MvPolynomial

variable {K ι : Type} [Field K] [Fintype ι] {n m : ℕ} {a : ι → Fin 2 → ℕ}
    {s : Shape a n m} (t : Four s)

variable (W : ∀ b, t.Rows K b)

theorem move_unit {L : Type} [Field L]
    (f : R K ι n →+* L) (hi : Function.Injective f) :
    IsUnit ((1 + t.move W).map f) := by
  let M : Mat (R K ι n) n := 1 + t.move W
  have e : constantCoeff M.det = 1 := by
    rw [RingHom.map_det]
    change (origin (1 + t.move W)).det = 1
    rw [origin_add,origin_one,move_zero,add_zero,det_one]
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  change (f.mapMatrix M).det ≠ 0
  rw [← RingHom.map_det,map_ne_zero_iff f hi]
  exact fun eq => zero_ne_one ((map_zero _).symm.trans (eq ▸ e))

theorem joint {L : Type} [Field L]
    (f : R K ι n →+* L) (hi : Function.Injective f)
    (g : ι → Frame L (Fin n))
    (h : ∀ i c r, g i c r = f (t.frames W i r c)) :
    ∃ P Q, Solution g (fun i => transpose m (a i)) 2 P ∧
      Solution g (fun i => transpose m (a i)) 2 Q ∧ P ≠ Q := by
  let M := (1 + t.move W).map f
  have hu := t.move_unit W f hi
  let e := LinearEquiv.ofBijective M.mulVecLin
    ⟨Matrix.mulVec_injective_of_isUnit hu, Matrix.mulVec_surjective_iff_isUnit.mpr hu⟩
  have pull (i : ι) (c r : Fin n) : e.symm (g i c) r = f (t.core W i r c) := by
    have eq : g i c = e (((t.core W i).map f).col c) := by
      change g i c = M *ᵥ ((t.core W i).map f).col c
      rw [← Matrix.col_mul_eq_mulVec_col,show M = (1 + t.move W).map f from rfl,← Matrix.map_mul]
      funext u
      exact h i c u
    rw [eq,e.symm_apply_apply]
    rfl
  have sol (b : Bool) : Solution g (fun i => transpose m (a i)) 2 (t.plane e b) := by
    refine t.solved e g b (fun i c h j => ?_) (fun i => ?_)
    · rw [pull,t.core_rect W i c b j h,map_zero]
    refine ⟨f (C (slope K b i) - t.error W i b),fun c hc => ?_⟩
    rw [pull,pull,← map_mul,← map_add,t.core_line W i c b hc,map_zero]
  exact ⟨_,_,sol false,sol true,t.different e⟩

include t in
theorem many (K : Type) [Field K] [CharZero K] : 1 < genericDegree K n m a := by
  let W := fun b => Classical.choice (t.rows_exist K b)
  let L := FractionRing (R K ι n)
  let f := IsScalarTower.toAlgHom K (R K ι n) L
  have hf : Function.Injective f := IsFractionRing.injective _ _
  have ind := (t.independent W).map' hf
  rw [genericDegree,dual_degree K s.size s.rows s.bound]
  exact many_of_independent (transpose_shape s) ind (t.joint W f.toRingHom hf)

end ThreePlane.Compute.Pieri.Double.Four
