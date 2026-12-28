module

public import ThreeGlobal.ExchangeLRProfilesLift

/-! Continuation to genuinely independent complex arrows. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Profiles

open Module Matrix Filter ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

open scoped Topology

variable [Fintype ι] {C : System ι n ℂ} {M : Motions ι n ℂ}

private theorem invertible (U : Space ι n →ₗ[ℂ] Changes ι n ℂ) :
    ∀ᶠ z in 𝓝 0, ∀ v, IsUnit (1 + U z v) := by
  apply eventually_all.mpr
  intro v
  have cc : Continuous fun z => (1 + U z v).det := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    rw [show (fun z => (1 + U z v) i j) = fun z =>
        (1 : Matrix (Fin (armDim v)) (Fin (armDim v)) ℂ) i j + U z v i j from rfl]
    apply continuous_const.add
    let f : Space ι n →ₗ[ℂ] ℂ :=
      { toFun := fun z => U z v i j
        map_add' := by intro x y; rw [map_add]; rfl
        map_smul' := by intro x y; rw [map_smul]; rfl }
    exact f.continuous_of_finiteDimensional
  have nz : (1 + U 0 v).det ≠ 0 := by simp
  filter_upwards [(cc.continuousAt (x := 0)).eventually_ne nz] with z hz
  rwa [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

theorem lift_free (h : M ∈ moves C)
    (surj : ∀ N : Motions ι n ℂ, ∃ Z, N - delta (arrows M) Z ∈ moves C) :
    ∃ (ar : ι → Arrows n ℂ) (g : Changes ι n ℂ) (P : Motions ι n ℂ),
      AlgebraicIndependent ℚ (entries ar) ∧ (∀ v, IsUnit (g v)) ∧ P ∈ moves C ∧
      ∀ b, g (armTarget b) * P b = matrixOf ar b * g (armSource b) := by
  obtain ⟨U,W,keep,eq⟩ := lift_velocity surj
  obtain ⟨f,hf,cf,good⟩ := implicit_quad (error_bilinear U W)
  let x := (reshape ι n).symm M
  have t : Tendsto (fun z => z - x) (𝓝 x) (𝓝 0) := by
    simpa only [id_eq,sub_self] using (show Tendsto id (𝓝 x) (𝓝 x) from tendsto_id).sub_const x
  have i : ∀ᶠ z in 𝓝 0, ∀ v, IsUnit (1 + U (f z) v) :=
    cf.tendsto.eventually (by rw [hf]; exact invertible U)
  obtain ⟨z,⟨hz,hg⟩,free⟩ := mem_closure_iff_nhds.mp (independent_dense (Entry ι n) x) _
    (t.eventually (good.and i))
  let y := z - x
  let v := f y
  refine ⟨unpack z,fun j => 1 + U v j,M + W v,by rw [entries_unpack]; exact free,hg,
    (moves C).add_mem h (keep _),?_⟩
  intro b
  have hz' : v - y + errorForm U W (y,v) (y,v) = 0 := hz
  have ht := congrFun (congrArg (reshape ι n) hz') b
  have sub (a b) : reshape ι n (a - b) = reshape ι n a - reshape ι n b := rfl
  rw [LinearEquiv.map_add,sub,errorForm,LinearEquiv.apply_symm_apply,show reshape ι n 0 = 0 from rfl,
    ← eq v,show reshape ι n y = reshape ι n z - M by
      rw [show y = z - (reshape ι n).symm M from rfl,sub,LinearEquiv.apply_symm_apply]] at ht
  simp only [Pi.sub_apply,Pi.add_apply,Pi.zero_apply,delta,LinearMap.coe_mk,AddHom.coe_mk,
    deltaAt,mat] at ht
  have hz'' : matrixOf (unpack z) b = reshape ι n z b := by rcases b with ⟨i,_|j⟩ <;> rfl
  simp only [hz'',Pi.add_apply,Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one]
  apply sub_eq_zero.mp
  rw [Matrix.sub_mul] at ht
  rw [← ht]
  abel

end ThreePlane.Compute.LR.Profiles
