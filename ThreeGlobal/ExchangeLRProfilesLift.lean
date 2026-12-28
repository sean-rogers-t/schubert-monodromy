module

public import ThreeGlobal.ExchangeLRProfilesBoth
public import ThreeGlobal.ExchangeLRProfilesInverse
public import ThreeGlobal.ExchangeLRFlagsDense

/-! Free perturbations of any incidence with surjective infinitesimal motion. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Profiles

open Module Matrix Filter ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

open scoped Topology

theorem independent_dense (T : Type) [Finite T] : Dense {x : T → ℂ | AlgebraicIndependent ℚ x} := by
  intro x
  let a : T → ℕ := fun _ => 0
  let h : T → Chart.Index 0 a := fun i => .inr ⟨i,0⟩
  let y : Chart.Data 1 0 a := fun j _ => Sum.elim Fin.elim0 (fun t => x t.1) j
  let f := fun z : Chart.Data 1 0 a => fun i => z (h i) 0
  have fc : Continuous f := continuous_pi fun i => (continuous_apply _).comp (continuous_apply _)
  apply mem_closure_iff_nhds.mpr
  intro s hs
  have hh : f ⁻¹' s ∈ 𝓝 y := (fc.continuousAt (x := y)).preimage_mem_nhds hs
  obtain ⟨z,hz,hf⟩ := mem_closure_iff_nhds.mp (Chart.free_dense y) _ hh
  refine ⟨f z,hz,(show Chart.Free z from hf).comp
    (fun i : T => (h i, (0 : Fin 1))) ?_⟩
  intro i j e
  exact (Sigma.mk.inj (Sum.inr.inj (Prod.mk.inj e).1)).1

abbrev Space (ι : Type) (n : ℕ) := Entry ι n → ℂ

def reshape (ι : Type) (n : ℕ) : Space ι n ≃ₗ[ℂ] Motions ι n ℂ where
  toFun := fun z b => Matrix.of fun i j => z ⟨b,i,j⟩
  invFun := fun M t => M t.1 t.2.1 t.2.2
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

variable [Fintype ι] {C : System ι n ℂ} {M : Motions ι n ℂ}

set_option synthInstance.maxHeartbeats 50000 in
theorem lift_velocity (surj : ∀ N : Motions ι n ℂ, ∃ Z, N - delta (arrows M) Z ∈ moves C) :
    ∃ (U : Space ι n →ₗ[ℂ] Changes ι n ℂ) (W : Space ι n →ₗ[ℂ] Motions ι n ℂ),
      (∀ z, W z ∈ moves C) ∧ ∀ z, delta (arrows M) (U z) + W z = reshape ι n z := by
  let f := (delta (arrows M)).coprod (moves C).subtype
  have hf : Function.Surjective f := by
    intro N
    obtain ⟨Z,hZ⟩ := surj N
    exact ⟨(Z,⟨_,hZ⟩),add_sub_cancel _ _⟩
  obtain ⟨s,hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  let t := s.comp (reshape ι n).toLinearMap
  exact ⟨(LinearMap.fst _ _ _).comp t, (moves C).subtype.comp ((LinearMap.snd _ _ _).comp t),
    fun z => (t z).2.property, fun z => DFunLike.congr_fun hs (reshape ι n z)⟩

def errorForm (U : Space ι n →ₗ[ℂ] Changes ι n ℂ)
    (W : Space ι n →ₗ[ℂ] Motions ι n ℂ) (z t : Space ι n × Space ι n) : Space ι n :=
  (reshape ι n).symm fun b =>
    U z.2 (armTarget b) * W t.2 b - reshape ι n z.1 b * U t.2 (armSource b)

omit [Fintype ι] in
theorem error_bilinear (U : Space ι n →ₗ[ℂ] Changes ι n ℂ)
    (W : Space ι n →ₗ[ℂ] Motions ι n ℂ) : IsBilinearMap ℂ (errorForm U W) := by
  constructor <;> intro a b c <;> apply (reshape ι n).injective <;> funext i <;>
    simp only [errorForm,LinearEquiv.apply_symm_apply,LinearMap.map_add,LinearMap.map_smul,
      LinearEquiv.map_add,LinearEquiv.map_smul,Pi.add_apply,Pi.smul_apply,
      Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Matrix.add_mul,Matrix.mul_add,
      Matrix.mul_smul,Matrix.smul_mul,smul_sub] <;> abel


end ThreePlane.Compute.LR.Profiles
