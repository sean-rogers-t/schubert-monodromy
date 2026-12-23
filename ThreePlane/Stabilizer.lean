module

public import ThreePlane.Trace
public import Mathlib.Algebra.DualNumber
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Stabilizer motions and higher ramification

We distinguish the inner infinitesimal point ε from the outer tangent
parameter δ. Both use Mathlib's dual numbers. We derive the commutator
trace equation from a power chart and an explicit lift hypothesis.
-/

@[expose] public section

namespace ThreePlane
open Module TensorProduct
open scoped DualNumber
open TrivSqZeroExt (inl inr)

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
  {A X : End F V} {H : Submodule F V}

section Trace

variable [FiniteDimensional F V]

/-- The trace annihilator of the stabilizer of H consists exactly of the
maps with image in H that kill H. -/
theorem trace_stabilizer_iff :
    (∀ Y : End F V, H.map Y ≤ H → LinearMap.trace F V (A * Y) = 0) ↔
    LinearMap.range A ≤ H ∧ H ≤ LinearMap.ker A := by
  constructor
  · intro h
    have hr : A ∈ traceRows (fun _ : Unit ↦ H) (fun _ ↦ H.dualAnnihilator) := by
      apply (mem_traceRows_iff (K := fun _ : Unit ↦ H) (L := fun _ ↦ H)).mpr
      intro Y hY
      exact h Y (Submodule.map_le_iff_le_comap.mpr (fun x hx ↦ hY () x hx))
    exact traceRows_range_ker hr (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  · rintro ⟨hr, hk⟩ Y hY
    let B := A.codRestrict H (fun v ↦ hr (A.mem_range_self v))
    have hz : (B.comp Y).comp H.subtype = 0 := by
      ext x
      exact hk (hY (Submodule.mem_map_of_mem x.property))
    change LinearMap.trace F V (H.subtype.comp (B.comp Y)) = 0
    rw [LinearMap.trace_comp_comm', hz, map_zero]

omit [FiniteDimensional F V] in
/-- Move the infinitesimal conjugation from a motion to the trace representative. -/
theorem trace_commutator (A X Y : End F V) :
    LinearMap.trace F V (A * (X * Y - Y * X)) =
      LinearMap.trace F V ((A * X - X * A) * Y) := by
  rw [mul_sub, sub_mul, map_sub, map_sub, ← mul_assoc, ← mul_assoc A Y X,
    LinearMap.trace_mul_cycle F A Y X]

/-- If the trace and its first conjugation coefficient vanish on the
stabilizer, the constant image lies in H and its X-velocity lies in H. -/
theorem trace_stabilizer_velocity
    (h₀ : ∀ Y : End F V, H.map Y ≤ H → LinearMap.trace F V (A * Y) = 0)
    (h₁ : ∀ Y : End F V, H.map Y ≤ H →
      LinearMap.trace F V (A * (X * Y - Y * X)) = 0) :
    LinearMap.range A ≤ H ∧ (LinearMap.range A).map X ≤ H := by
  have ha := (trace_stabilizer_iff.mp h₀).1
  have hd : LinearMap.range (A * X - X * A) ≤ H :=
    (trace_stabilizer_iff.mp fun Y hY ↦ (trace_commutator A X Y).symm.trans (h₁ Y hY)).1
  refine ⟨ha, ?_⟩
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  have hc : A (X v) - X (A v) ∈ H := hd ((A * X - X * A).mem_range_self v)
  simpa using H.sub_mem (ha (A.mem_range_self (X v))) hc

/-- The same test fixes the span of all the images to first order. -/
theorem trace_stabilizer_iSup {B : ι → End F V}
    (h₀ : ∀ i (Y : End F V), H.map Y ≤ H → LinearMap.trace F V (B i * Y) = 0)
    (h₁ : ∀ i (Y : End F V), H.map Y ≤ H →
      LinearMap.trace F V (B i * (X * Y - Y * X)) = 0) :
    (⨆ i, LinearMap.range (B i)) ≤ H ∧ (⨆ i, LinearMap.range (B i)).map X ≤ H := by
  have h := fun i ↦ trace_stabilizer_velocity (h₀ i) (h₁ i)
  rw [Submodule.map_iSup]
  exact ⟨iSup_le fun i ↦ (h i).1, iSup_le fun i ↦ (h i).2⟩

end Trace

section Scalar

/-- The outer dual number records the ambient derivative, including when t
already belongs to a ring with nilpotents. -/
theorem dual_pow_derivative {R : Type*} [CommRing R] (q : ℕ) (t u : R) :
    ((inl t + inr u : R[ε]) ^ q).snd = (q : R) * t ^ (q - 1) * u := by
  simp [TrivSqZeroExt.snd_pow, nsmul_eq_mul, smul_eq_mul, Nat.pred_eq_sub_one, mul_assoc]

/-- At the infinitesimal point t = ε the base coordinate and its full
ambient differential vanish for powers q > 2. -/
theorem eps_power_gt_two {q : ℕ} (hq : 2 < q) (u : F[ε]) :
    (inl ε + inr u : DualNumber F[ε]) ^ q = 0 := by
  apply TrivSqZeroExt.ext
  · simp only [TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.fst_zero]
    exact pow_eq_zero_of_le hq.le DualNumber.eps_pow_two
  · rw [dual_pow_derivative, pow_eq_zero_of_le (show 2 ≤ q - 1 by omega)
      DualNumber.eps_pow_two, mul_zero, zero_mul, TrivSqZeroExt.snd_zero]

/-- At q = 2 the derivative can survive on the same infinitesimal point. -/
theorem eps_square_derivative_ne_zero (F : Type*) [Field F] [CharZero F] :
    ((inl (ε : F[ε]) + inr 1 : DualNumber F[ε]) ^ 2).snd ≠ 0 := by
  intro h
  have hz := congrArg TrivSqZeroExt.snd h
  simp [pow_two] at hz

end Scalar

section Ring

variable {R S : Type*} [CommRing R] [Ring S] [Algebra R S] {a : R}

/-- The negative infinitesimal change of frame undoes the positive one. -/
theorem squareZero_inverse (ha : a * a = 0) (X : S) :
    (1 - a • X) * (1 + a • X) = 1 := by
  rw [sub_mul, one_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, ha,
    zero_smul, add_zero, add_sub_cancel_right]

/-- The positive change of frame also undoes the negative one. -/
theorem squareZero_inverse' (ha : a * a = 0) (X : S) :
    (1 + a • X) * (1 - a • X) = 1 := by
  have h := squareZero_inverse ha (-X)
  rw [smul_neg, sub_neg_eq_add, ← sub_eq_add_neg] at h
  exact h

/-- Exact conjugation in an algebra over a ring with a square-zero scalar. -/
theorem squareZero_conjugate (ha : a * a = 0) (X Y : S) :
    (1 + a • X) * Y * (1 - a • X) = Y + a • (X * Y - Y * X) := by
  have hz : a • X * Y * a • X = 0 := by
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, ha, zero_smul]
  rw [mul_sub, mul_one, add_mul, one_mul, add_mul, hz, add_zero, smul_mul_assoc,
    mul_smul_comm, smul_sub, add_sub_assoc]

end Ring

section OuterMotion

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Over a possibly nonreduced coefficient ring, the outer infinitesimal
motion 1 + δY is an actual automorphism with inverse 1 - δY. -/
noncomputable def outerMotion (Y : End R M) :
    (R[ε] ⊗[R] M) ≃ₗ[R[ε]] (R[ε] ⊗[R] M) :=
  LinearEquiv.ofLinearMap
    (1 + (ε : R[ε]) • Y.baseChange R[ε] : End R[ε] (R[ε] ⊗[R] M))
    (1 - (ε : R[ε]) • Y.baseChange R[ε] : End R[ε] (R[ε] ⊗[R] M))
    (squareZero_inverse' (R := R[ε]) (S := End R[ε] (R[ε] ⊗[R] M))
      (a := ε) (DualNumber.eps_mul_eps (R := R)) (Y.baseChange R[ε]))
    (squareZero_inverse (R := R[ε]) (S := End R[ε] (R[ε] ⊗[R] M))
      (a := ε) (DualNumber.eps_mul_eps (R := R)) (Y.baseChange R[ε]))

/-- The stabilizer gives an equality of submodules over the outer dual numbers. -/
theorem outerMotion_preserves {L : Submodule R M} {Y : End R M} (hY : L.map Y ≤ L) :
    (L.baseChange R[ε]).map (outerMotion Y).toLinearMap = L.baseChange R[ε] := by
  have h := Submodule.baseChange_mono R[ε] hY
  rw [Submodule.baseChange_map] at h
  have hm {v} (hv : v ∈ L.baseChange R[ε]) :
      (ε : R[ε]) • Y.baseChange R[ε] v ∈ L.baseChange R[ε] :=
    (L.baseChange R[ε]).smul_mem _ (h (Submodule.mem_map_of_mem hv))
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    exact (L.baseChange R[ε]).add_mem hv (hm hv)
  · intro v hv
    exact ⟨(outerMotion Y).symm v, (L.baseChange R[ε]).sub_mem hv (hm hv),
      (outerMotion Y).apply_symm_apply v⟩

/-- For every flag step, its intersection with the fixed plane is transported
by the same automorphism. This statement applies with R itself a dual ring. -/
theorem outerMotion_intersection {L : Submodule R M} {Y : End R M} (hY : L.map Y ≤ L)
    (P : Submodule R[ε] (R[ε] ⊗[R] M)) :
    (L.baseChange R[ε] ⊓ P).map (outerMotion Y).toLinearMap =
      L.baseChange R[ε] ⊓ P.map (outerMotion Y).toLinearMap := by
  rw [Submodule.map_inf _ (outerMotion Y).injective, outerMotion_preserves hY]

end OuterMotion

section Dual

/-- The velocity X moves the extended plane by the automorphism 1 + εX. -/
noncomputable def movedPlane (H : Submodule F V) (X : End F V) :
    Submodule F[ε] (F[ε] ⊗[F] V) :=
  (H.baseChange F[ε]).map (outerMotion X).toLinearMap

/-- A constant motion conjugated into the moving frame. -/
noncomputable def movedMotion (X Y : End F V) : End F[ε] (F[ε] ⊗[F] V) :=
  (1 + (ε : F[ε]) • X.baseChange F[ε]) * Y.baseChange F[ε] *
    (1 - (ε : F[ε]) • X.baseChange F[ε])

theorem movedMotion_expand (X Y : End F V) :
    movedMotion X Y = Y.baseChange F[ε] +
      (ε : F[ε]) • (X * Y - Y * X).baseChange F[ε] := by
  rw [LinearMap.baseChange_sub, LinearMap.baseChange_mul, LinearMap.baseChange_mul]
  exact squareZero_conjugate (R := F[ε]) (S := End F[ε] (F[ε] ⊗[F] V)) (a := ε)
    (DualNumber.eps_mul_eps (R := F))
    (X.baseChange F[ε] : End F[ε] (F[ε] ⊗[F] V)) (Y.baseChange F[ε])

/-- Conjugation transports every stabilizer motion to a genuine stabilizer
of the deformed submodule over the dual numbers. -/
theorem movedMotion_preserves {Y : End F V} (hY : H.map Y ≤ H) (X : End F V) :
    (movedPlane H X).map (movedMotion X Y) ≤ movedPlane H X := by
  have hY' := Submodule.baseChange_mono F[ε] hY
  rw [Submodule.baseChange_map] at hY'
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  change outerMotion X (Y.baseChange F[ε] ((outerMotion X).symm (outerMotion X v))) ∈
    (H.baseChange F[ε]).map (outerMotion X).toLinearMap
  rw [LinearEquiv.symm_apply_apply]
  exact Submodule.mem_map_of_mem (hY' (Submodule.mem_map_of_mem hv))

variable [FiniteDimensional F V]

/-- Compute the actual trace over dual numbers using base change. -/
theorem movedMotion_trace (A X Y : End F V) :
    LinearMap.trace F[ε] _ (A.baseChange F[ε] * movedMotion X Y) =
    inl (LinearMap.trace F V (A * Y)) +
      inr (LinearMap.trace F V (A * (X * Y - Y * X))) := by
  rw [movedMotion_expand, mul_add, mul_smul_comm, ← LinearMap.baseChange_mul,
    ← LinearMap.baseChange_mul, map_add, map_smul, LinearMap.trace_baseChange,
    LinearMap.trace_baseChange, TrivSqZeroExt.algebraMap_eq_inl]
  apply TrivSqZeroExt.ext <;> simp

end Dual

section ConstantPlane

/-- Undo the first-order change of frame when testing membership. -/
theorem mem_movedPlane_iff {z : F[ε] ⊗[F] V} :
    z ∈ movedPlane H X ↔ z - (ε : F[ε]) • X.baseChange F[ε] z ∈ H.baseChange F[ε] := by
  change z ∈ (H.baseChange F[ε]).map (outerMotion X).toLinearMap ↔
    (outerMotion X).symm z ∈ H.baseChange F[ε]
  constructor
  · rintro ⟨w, hw, rfl⟩
    change (outerMotion X).symm (outerMotion X w) ∈ H.baseChange F[ε]
    rwa [LinearEquiv.symm_apply_apply]
  · intro hw
    exact ⟨_, hw, (outerMotion X).apply_symm_apply z⟩

/-- Separate the two coefficients in the quotient by H. -/
theorem constant_mem_movedPlane_iff {v : V} :
    (1 : F[ε]) ⊗ₜ[F] v ∈ movedPlane H X ↔ v ∈ H ∧ X v ∈ H := by
  rw [mem_movedPlane_iff, LinearMap.baseChange_tmul, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one]
  constructor
  · intro h
    have hq : H.map H.mkQ ≤ ⊥ := by
      rintro _ ⟨x, hx, rfl⟩
      exact (Submodule.mem_bot F).mpr ((Submodule.Quotient.mk_eq_zero H).mpr hx)
    have hle := Submodule.baseChange_mono F[ε] hq
    rw [Submodule.baseChange_map, Submodule.baseChange_bot] at hle
    have hz := (Submodule.mem_bot _).mp (hle (Submodule.mem_map_of_mem h))
    rw [map_sub, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, sub_eq_zero] at hz
    have coeff (ℓ : F[ε] →ₗ[F] F) : ℓ 1 • H.mkQ v = ℓ ε • H.mkQ (X v) := by
      simpa only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul] using
        congrArg (fun t ↦ TensorProduct.lid F (V ⧸ H) ((ℓ.rTensor (V ⧸ H)) t)) hz
    constructor
    · apply (Submodule.Quotient.mk_eq_zero H).mp
      simpa using coeff (TrivSqZeroExt.fstHom F F F).toLinearMap
    · apply (Submodule.Quotient.mk_eq_zero H).mp
      simpa using (coeff (TrivSqZeroExt.sndHom F F)).symm
  · rintro ⟨hv, hx⟩
    exact (H.baseChange F[ε]).sub_mem (Submodule.tmul_mem_baseChange_of_mem _ hv)
      (Submodule.tmul_mem_baseChange_of_mem _ hx)

/-- A fixed subspace remains in the moving plane precisely when it starts
in the plane and its velocity vanishes modulo the plane. -/
theorem baseChange_le_movedPlane_iff {E : Submodule F V} :
    E.baseChange F[ε] ≤ movedPlane H X ↔ E ≤ H ∧ E.map X ≤ H := by
  rw [Submodule.baseChange_le_iff_le_comap, Submodule.map_le_iff_le_comap]
  constructor
  · intro h
    have hv (v : V) (hm : v ∈ E) := constant_mem_movedPlane_iff (H := H) (X := X)
      (v := v) |>.mp (h hm)
    exact ⟨fun v hm ↦ (hv v hm).1, fun v hm ↦ (hv v hm).2⟩
  · rintro ⟨he, hX⟩ v hv
    exact constant_mem_movedPlane_iff.mpr ⟨he hv, hX hv⟩

end ConstantPlane

section Power

/-- The scalar compatibility supplied by a local power chart. The inner
dual number is the infinitesimal point. For each single-flag motion preserving
the lifted plane, the outer dual number records a tangent lift of its normal
coordinate under t ↦ t^q, with arbitrary source velocity u. -/
def PowerStabilizer (q : ℕ) (H : Submodule F V) (X : End F V) (B : ι → End F V) : Prop :=
  ∀ i (Y : End F[ε] (F[ε] ⊗[F] V)), (movedPlane H X).map Y ≤ movedPlane H X →
    ∃ u : F[ε], (inl ε + inr u : DualNumber F[ε]) ^ q =
      inl ((ε : F[ε]) ^ q) + inr (LinearMap.trace F[ε] _ ((B i).baseChange F[ε] * Y))

variable {q : ℕ} {B : ι → End F V}

/-- The scalar chart forces the full trace over the dual numbers to vanish. -/
theorem PowerStabilizer.zero_trace (h : PowerStabilizer q H X B) (hq : 2 < q)
    (i : ι) (Y : End F[ε] (F[ε] ⊗[F] V)) (hY : (movedPlane H X).map Y ≤ movedPlane H X) :
    LinearMap.trace F[ε] _ ((B i).baseChange F[ε] * Y) = 0 := by
  obtain ⟨u, hu⟩ := h i Y hY
  rw [eps_power_gt_two hq] at hu
  simpa using congrArg TrivSqZeroExt.snd hu.symm

variable [FiniteDimensional F V]

/-- Both the constant and the commutator trace equations follow by evaluating
the scalar compatibility on explicit conjugated stabilizer motions. -/
theorem PowerStabilizer.trace_coeffs (h : PowerStabilizer q H X B) (hq : 2 < q)
    (i : ι) (Y : End F V) (hY : H.map Y ≤ H) :
    LinearMap.trace F V (B i * Y) = 0 ∧
    LinearMap.trace F V (B i * (X * Y - Y * X)) = 0 := by
  have hz := h.zero_trace hq i _ (movedMotion_preserves hY X)
  rw [movedMotion_trace] at hz
  simpa [TrivSqZeroExt.ext_iff] using hz

/-- At higher order the velocity fixes the combined conormal image modulo H. -/
theorem PowerStabilizer.fixed_velocity (h : PowerStabilizer q H X B) (hq : 2 < q) :
    (⨆ i, LinearMap.range (B i)) ≤ H ∧ (⨆ i, LinearMap.range (B i)).map X ≤ H :=
  trace_stabilizer_iSup (fun i Y hY ↦ (h.trace_coeffs hq i Y hY).1)
    (fun i Y hY ↦ (h.trace_coeffs hq i Y hY).2)

/-- The constant extension of the entire image lies in the moving plane. -/
theorem PowerStabilizer.fixed_image (h : PowerStabilizer q H X B) (hq : 2 < q) :
    (⨆ i, LinearMap.range (B i)).baseChange F[ε] ≤ movedPlane H X :=
  baseChange_le_movedPlane_iff.mpr (h.fixed_velocity hq)

/-- An obstruction to fixing the combined image excludes every higher order. -/
theorem PowerStabilizer.order_two (h : PowerStabilizer q H X B) (hq : 2 ≤ q)
    (hobs : ¬ (⨆ i, LinearMap.range (B i)).map X ≤ H) : q = 2 := by
  rcases hq.eq_or_lt with he | ht
  · exact he.symm
  · exact (hobs (h.fixed_velocity ht).2).elim

end Power

section Chart

variable [FiniteDimensional F V]

/-- A scalar linear functional after extension of scalars is determined by
its values on constant endomorphisms. -/
theorem trace_baseChange_ext {R : Type*} [CommRing R] [Algebra F R]
    (A : End F V) (L : End R (R ⊗[F] V) →ₗ[R] R)
    (h : ∀ Y : End F V, L (Y.baseChange R) = algebraMap F R (LinearMap.trace F V (A * Y)))
    (Z : End R (R ⊗[F] V)) :
    L Z = LinearMap.trace R _ (A.baseChange R * Z) := by
  classical
  let T := R ⊗[F] V
  let f : End R (R ⊗[F] V) →ₗ[R] R :=
    (LinearMap.trace R _).comp (LinearMap.llcomp R T T T (A.baseChange R))
  suffices L = f by
    rw [this]
    rfl
  let b := Module.Free.chooseBasis F V
  apply (Algebra.TensorProduct.basis R b).end.ext
  intro ij
  rw [← Module.Basis.baseChange_end, h]
  change _ = LinearMap.trace R _ (A.baseChange R * (b.end ij).baseChange R)
  rw [← LinearMap.baseChange_mul, LinearMap.trace_baseChange]

/-- Differential of (t,x) ↦ (t^q,x) evaluated at t = ε, with W the space
of coordinates along the branch. -/
noncomputable def powerDifferential (F W : Type*) [Field F] [AddCommGroup W] [Module F[ε] W]
    (q : ℕ) : (F[ε] × W) →ₗ[F[ε]] F[ε] × W :=
  (((q : F[ε]) * (ε : F[ε]) ^ (q - 1)) • LinearMap.id).prodMap LinearMap.id

variable {W : Type*} [AddCommGroup W] [Module F[ε] W]

/-- The normal row is exactly the outer dual coefficient of the power. -/
theorem powerDifferential_spec (q : ℕ) (w : F[ε] × W) :
    (inl ε + inr w.1 : DualNumber F[ε]) ^ q =
      inl ((ε : F[ε]) ^ q) + inr ((powerDifferential F W q) w).1 := by
  apply TrivSqZeroExt.ext
  · simp
  · rw [dual_pow_derivative]
    simp [powerDifferential, smul_eq_mul]

/-- In power coordinates the remaining geometric input is that each lifted
stabilizer motion lies in the image of the ambient differential. The normal
formula is needed only on the original constant endomorphisms. -/
theorem PowerStabilizer.of_coordinates {q : ℕ} {B : ι → End F V}
    (act : ι → End F[ε] (F[ε] ⊗[F] V) →ₗ[F[ε]] F[ε] × W)
    (hbase : ∀ i (Y : End F V), (act i (Y.baseChange F[ε])).1 =
      inl (LinearMap.trace F V (B i * Y)))
    (hlift : ∀ i Y,
      ((movedPlane H X).baseChange (DualNumber F[ε])).map (outerMotion Y).toLinearMap =
        (movedPlane H X).baseChange (DualNumber F[ε]) →
      act i Y ∈ LinearMap.range (powerDifferential F W q)) :
    PowerStabilizer q H X B := by
  intro i Y hY
  obtain ⟨w, hw⟩ := hlift i Y (outerMotion_preserves hY)
  have ht : (act i Y).1 = LinearMap.trace F[ε] _ ((B i).baseChange F[ε] * Y) :=
    trace_baseChange_ext (B i) ((LinearMap.fst F[ε] F[ε] W).comp (act i)) (hbase i) Y
  exact ⟨w.1, by rw [powerDifferential_spec, hw, ht]⟩

end Chart

end ThreePlane
