module

public import Schubert.DetectTranscendence
public import Schubert.Rigidity
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Descent by mixed derivatives

In a characteristic-zero Galois extension of a rational function field
over algebraically closed constants, a common bound on the length of
nonvanishing iterated partial derivatives forces an element back into
the rational function field. No ramification assumption occurs here.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Place

open Schubert.Derivative

variable {K E ι : Type*} [Field K] [Field E] [Algebra K E]
  (D : ι → Derivation K E E)

/-- Every ordered sequence of exactly this many derivatives kills the
element. At length zero this means the element itself vanishes. -/
def MixedVanish : ℕ → E → Prop
  | 0, z => z = 0
  | n+1, z => ∀ i, MixedVanish n (D i z)

variable [CharZero E] [Fintype ι] [DecidableEq ι] (x : ι → E)
  (alg : Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range x)) E)
  (coord : ∀ i j, D i (x j) = if i = j then 1 else 0)

include alg coord in
/-- The joint kernel of coordinate derivatives consists of algebraic constants. -/
theorem joint_algebraic (w : E) (h : ∀ i, D i w = 0) : IsAlgebraic K w := by
  by_contra ht
  obtain ⟨d, hd⟩ := detect_transcendence w ht
  let L : Derivation K E E := ∑ i, d (x i) • D i
  have ev (v : E) : L v = ∑ i, d (x i) * D i v := by
    change (L : E →ₗ[K] E) v = _
    unfold L
    rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    simp only [Derivation.coeFn_coe, smul_apply, smul_eq_mul]
  have van : ∀ t ∈ Set.range x, (d - L) t = 0 := by
    rintro _ ⟨j, rfl⟩
    change d (x j) - L (x j) = 0
    simp [ev, coord]
  have hz := rigid _ alg (d - L) van w
  change d w - L w = 0 at hz
  simp [ev, hd, h] at hz

include alg coord in
omit [Fintype ι] in
/-- The uniqueness on the generators implies Galois equivariance. -/
theorem partial_equivariant (σ : E ≃ₐ[K] E) (fixes : ∀ j, σ (x j) = x j)
    (i : ι) (z : E) : D i (σ z) = σ (D i z) := by
  let f := σ.symm.toLinearEquiv.toLinearMap.comp
    ((D i).toLinearMap.comp σ.toLinearEquiv.toLinearMap)
  let δ : Derivation K E E := Derivation.mk' f (by
    intro a b
    change σ.symm (D i (σ (a * b))) =
      a • σ.symm (D i (σ b)) + b • σ.symm (D i (σ a))
    rw [map_mul, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul, AlgEquiv.symm_apply_apply])
  have van : ∀ t ∈ Set.range x, (δ - D i) t = 0 := by
    rintro _ ⟨j, rfl⟩
    change σ.symm (D i (σ (x j))) - D i (x j) = 0
    rw [fixes, coord]
    split <;> simp
  have hz := rigid _ alg (δ - D i) van z
  change σ.symm (D i (σ z)) - D i z = 0 at hz
  exact σ.symm_apply_eq.mp (sub_eq_zero.mp hz)

/-- A nonzero additive translation cannot act on an algebraic element in
characteristic zero. We only use finiteness on the simple subextension. -/
private theorem translation_fixed {F : Type*} [Field F] [Algebra F E]
    [Algebra.IsAlgebraic F E] (σ : E ≃ₐ[F] E) (z : E)
    (h : σ (σ z - z) = σ z - z) : σ z = z := by
  let L := IntermediateField.adjoin F ({z} : Set E)
  have : FiniteDimensional F L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  obtain ⟨m, n, hmn, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (σ ^ n).toAlgHom.comp L.val)
  have same : (σ ^ m) z = (σ ^ n) z :=
    DFunLike.congr_fun he (IntermediateField.AdjoinSimple.gen F z)
  have orbit (r : ℕ) : (σ ^ r) z = z + (r : E) * (σ z - z) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_add, map_mul, map_natCast, h,
        Nat.cast_succ, add_mul, one_mul]
      abel
  rw [orbit, orbit, add_right_inj] at same
  by_contra hne
  exact hmn (Nat.cast_injective (R := E) (mul_right_cancel₀ (sub_ne_zero.mpr hne) same))

include alg coord in
/-- Mixed vanishing gives descent to any Galois base containing the coordinates.
Over nonclosed constants descent can fail already at order one. -/
theorem mixed_descent [IsAlgClosed K] (F : Type*) [Field F] [Algebra K F] [Algebra F E]
    [IsScalarTower K F E] [IsGalois F E] (hx : ∀ i, x i ∈ Set.range (algebraMap F E))
    {n : ℕ} {z : E} (h : MixedVanish D n z) :
    ∃ c : F, algebraMap F E c = z := by
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) z).mpr
  intro σ
  have fixes (i : ι) : σ.restrictScalars K (x i) = x i := by
    obtain ⟨c, hc⟩ := hx i
    rw [← hc, AlgEquiv.restrictScalars_apply, σ.commutes]
  induction n generalizing z with
  | zero =>
    change z = 0 at h
    rw [h, map_zero]
  | succ n ih =>
    apply translation_fixed
    have hw : ∀ i, D i (σ z - z) = 0 := by
      intro i
      rw [map_sub]
      apply sub_eq_zero.mpr
      exact (partial_equivariant D x alg coord (σ.restrictScalars K) fixes i z).trans (ih (h i))
    have ha := joint_algebraic D x alg coord (σ z - z) hw
    let L := IntermediateField.adjoin K ({σ z - z} : Set E)
    have : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional ha.isIntegral
    have hz : σ z - z ∈ L := IntermediateField.subset_adjoin K _ rfl
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic L] at hz
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hz
    rw [← ha]
    exact (σ.restrictScalars K).commutes a

section Scaling

variable {Ω : Type*} [Field Ω] [Algebra K Ω] (S : Subring E) (O : Subring Ω)
    (γ : E →+* Ω) (t : Ω) (δ : ι → Derivation K Ω Ω)
    (stable : ∀ i, ∀ y ∈ S, D i y ∈ S)
    (regular : ∀ i, ∀ a ∈ O, δ i a ∈ O)
    (nonzero : t ≠ 0) (constant : ∀ i, δ i t = 0)
    (scale : ∀ i y, δ i (γ y) = t⁻¹ * γ (D i y))
    (separate : ∀ y ∈ S, (∃ a ∈ O, γ y = t * a) → y = 0)

include stable regular nonzero constant scale separate in
omit [CharZero E] [Fintype ι] [DecidableEq ι] in
/-- A pole bound of m gives vanishing after m+1 derivatives.
The separation hypothesis concerns the whole chosen ring O. In an
application at infinity one can use the intersection over all places,
since a test at only one prolongation need not detect zero. -/
theorem scaled_vanishing {m : ℕ} {z : E} (hz : z ∈ S)
    (bound : t ^ m * γ z ∈ O) : MixedVanish D (m+1) z := by
  have step (i : ι) (r : ℕ) (y : E) :
      t ^ r * γ (D i y) = t * δ i (t ^ r * γ y) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow, constant, scale,
      smul_zero, smul_zero, smul_zero, add_zero, smul_eq_mul]
    rw [← mul_assoc, mul_comm t, mul_assoc, ← mul_assoc t, mul_inv_cancel₀ nonzero, one_mul]
  induction m generalizing z with
  | zero =>
    intro i
    apply separate _ (stable i z hz)
    exact ⟨_, regular i _ bound, by simpa only [pow_zero, one_mul] using step i 0 z⟩
  | succ m ih =>
    intro i
    apply ih (stable i z hz)
    have eq : t ^ m * γ (D i z) = δ i (t ^ (m+1) * γ z) := by
      apply mul_left_cancel₀ nonzero
      rw [← mul_assoc, ← pow_succ', step]
    rw [eq]
    exact regular i _ bound

include alg coord stable regular nonzero constant scale separate in
/-- Descent from a stable integral ring and a scaled pole bound at infinity.
The local stability and separation conditions are explicit inputs. -/
theorem scaled_descent [IsAlgClosed K] (F : Type*) [Field F] [Algebra K F] [Algebra F E]
    [IsScalarTower K F E] [IsGalois F E] (hx : ∀ i, x i ∈ Set.range (algebraMap F E))
    {m : ℕ} {z : E} (hz : z ∈ S) (bound : t ^ m * γ z ∈ O) :
    ∃ c : F, algebraMap F E c = z :=
  mixed_descent D x alg coord F hx
    (scaled_vanishing D S O γ t δ stable regular nonzero constant scale separate hz bound)

end Scaling

end ThreePlane.Place
