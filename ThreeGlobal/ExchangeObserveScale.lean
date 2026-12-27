module

public import ThreeGlobal.ExchangeObserveBase

/-!
# Scaling a preserved vertex subspace and its extension entries
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile Block CutField

variable {K L ι J T : Type} [Field K] [Field L] [Algebra K L]
  {n : ℕ} {a : ArmVertex ι n → ℕ}

variable {e : J ≃ Block.Index a ⊕ T} {p : MvPolynomial J K} {σ : VectorZ ι n}
  {X : VertexMaps a a L} {I : Subspaces a L} {M Z : Family a L}

namespace Projection

/-- Multiply the image of a projector by `t`, leaving its kernel fixed. -/
def dilate (X : VertexMaps a a L) (t : L) : VertexMaps a a L :=
  fun v => 1 + (t-1) • X v

variable (d : Projection ⊥ I X)
include d

theorem on_image (v x) (hx : x ∈ I v) : X v *ᵥ x = x :=
  (sub_eq_zero.mp (show x - X v *ᵥ x = 0 from d.rest v x hx)).symm

theorem det_dilate (t : L) (v) :
    (dilate X t v).det = t ^ finrank L (I v) := by
  let f := (dilate X t v).mulVecLin
  have aux (x) : f x = x + (t-1) • (X v *ᵥ x) := by
    rw [show f = _ from rfl,Matrix.mulVecLin_apply,dilate,add_mulVec,one_mulVec,smul_mulVec]
  have onI (x) (hx : x ∈ I v) : f x = t • x := by
    rw [aux,d.on_image v x hx,sub_smul,one_smul,add_sub_cancel]
  have h : I v ≤ (I v).comap f := by
    intro x hx
    change f x ∈ I v
    rw [onI x hx]
    exact (I v).smul_mem t hx
  have hr : f.restrict h = t • LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (onI x.1 x.2)
  have hq : (I v).mapQ (I v) f h = LinearMap.id := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := (I v).mkQ_surjective y
    apply (Submodule.Quotient.eq (I v)).mpr
    change f x - x ∈ I v
    rw [aux,add_sub_cancel_left]
    exact (I v).smul_mem _ (d.land v x)
  rw [← Matrix.det_mulVecLin,LinearMap.det_eq_det_mul_det (I v) f h,hr,hq,
    LinearMap.det_smul,LinearMap.det_id,LinearMap.det_id,mul_one,mul_one]

theorem dilate_intertwines (u : Intertwines M M X) (z : Window I I Z) (t : L) :
    Intertwines (M + Z) (M + t • Z) (dilate X t) := by
  intro b
  have l : X (armTarget b) * Z b = Z b := by
    apply Matrix.mulVec_injective
    funext x
    rw [← mulVec_mulVec]
    exact d.on_image _ _ (z.2 b x)
  have r : Z b * X (armSource b) = 0 := by
    apply Matrix.mulVec_injective
    funext x
    rw [← mulVec_mulVec,Matrix.zero_mulVec]
    exact z.1 b _ (d.land _ x)
  simp only [Pi.add_apply,Pi.smul_apply,dilate,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,u b,l,r,smul_zero,add_zero]
  rw [sub_smul (t : L) 1 (Z b),one_smul]
  abel

theorem extension (m : keeps M I) :
    ∃ N Z, Intertwines N N X ∧ Window I I Z ∧ M = N + Z := by
  refine ⟨split X M,first X M,d.commutes,d.first_window (keeps_bot _),?_⟩
  have he : last X M = 0 := by
    funext b
    apply Matrix.mulVec_injective
    funext x
    rw [Pi.zero_apply,Matrix.zero_mulVec]
    exact (d.last_window m).2 b x
  rw [split,he,sub_zero,sub_add_cancel]

end Projection

variable [Fintype ι]

theorem characterWeight.eval (σ : VectorZ ι n) (U : VertexMaps a a L)
    {t : L} (ht : t ≠ 0) (h : ∀ v, (U v).det = t ^ finrank L (I v)) :
    (∏ v, (U v).det ^ σ v) = t ^ characterWeight σ (ranks I) := by
  classical
  change _ = t ^ (∑ v, (finrank L (I v) : ℤ) * σ v)
  generalize (Finset.univ : Finset (ArmVertex ι n)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    rw [Finset.prod_insert hv, Finset.sum_insert hv, zpow_add₀ ht, zpow_mul,
      zpow_natCast, h v, ih]

theorem Covariant.dilate (h : Covariant L e p σ) (d : Projection ⊥ I X)
    (u : Intertwines M M X) (z : Window I I Z) {t : L} (ht : t ≠ 0) :
    plug K e (values (M+t • Z)) p =
      MvPolynomial.C (t ^ characterWeight σ (ranks I)) * plug K e (values (M+Z)) p := by
  rw [h _ _ _ (fun v => by rw [d.det_dilate]; exact pow_ne_zero _ ht)
    (d.dilate_intertwines u z t),characterWeight.eval _ _ ht (d.det_dilate t)]

end ThreePlane.Exchange.Obstruction
