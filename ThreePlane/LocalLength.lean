module

public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring

/-!
# Second-order lifts in an augmented algebra

A nonzero tangent in a one-dimensional tangent space either extends to
second order, or identifies a nilpotent augmented algebra with a vector
space of dimension two. No characteristic restriction is required.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.LocalLength

open Module

variable {L A : Type*} [Field L] [CommRing A] [Algebra L A]

/-- The augmentation ideal of the rational point. -/
abbrev augIdeal (π : A →ₐ[L] L) : Ideal A := RingHom.ker π.toRingHom

/-- Product rule for the coefficient of ε in an augmented algebra map. -/
def First (π : A →ₐ[L] L) (d : A →ₗ[L] L) : Prop :=
  ∀ x y, d (x * y) = π x * d y + d x * π y

/-- Product rule for the coefficient of ε², with the first coefficient fixed. -/
def Second (π : A →ₐ[L] L) (d e : A →ₗ[L] L) : Prop :=
  ∀ x y, e (x * y) = π x * e y + d x * d y + e x * π y

/-- Every tangent at the augmentation is a scalar multiple of d. -/
def Spans (π : A →ₐ[L] L) (d : A →ₗ[L] L) : Prop :=
  ∀ f : A →ₗ[L] L, First π f → ∃ a : L, f = a • d

/-- Project along the constants onto the augmentation ideal. -/
def center (π : A →ₐ[L] L) : A →ₗ[L] A :=
  LinearMap.id - (Algebra.linearMap L A).comp π.toLinearMap

variable {π : A →ₐ[L] L} {d e : A →ₗ[L] L} {t : A}

theorem center_apply (π : A →ₐ[L] L) (x : A) :
    center π x = x - algebraMap L A (π x) := rfl

theorem center_mem (π : A →ₐ[L] L) (x : A) : center π x ∈ augIdeal π := by
  change π (center π x) = 0
  rw [center_apply, map_sub, π.commutes]
  exact sub_self _

theorem center_of_mem {x : A} (hx : x ∈ augIdeal π) : center π x = x := by
  have hz : π x = 0 := hx
  rw [center_apply, hz, map_zero, sub_zero]

theorem center_product (π : A →ₐ[L] L) (x y : A) :
    center π (x * y) = π x • center π y + π y • center π x + center π x * center π y := by
  simp only [center_apply, map_mul, Algebra.smul_def]
  ring

theorem First.one (hd : First π d) : d 1 = 0 := by
  have h := hd 1 1
  rw [one_mul, map_one π, one_mul, mul_one] at h
  exact add_left_cancel ((add_zero _).trans h).symm

theorem First.center_eq (hd : First π d) (x : A) : d (center π x) = d x := by
  rw [center_apply, map_sub, Algebra.algebraMap_eq_smul_one, map_smul, hd.one, smul_zero, sub_zero]

/-- A normalized parameter in the augmentation ideal. -/
theorem First.normalized (hd : First π d) (hne : d ≠ 0) :
    ∃ t ∈ augIdeal π, d t = 1 := by
  have hex : ∃ x, d x ≠ 0 := by
    by_contra! h
    exact hne (LinearMap.ext h)
  obtain ⟨x, hx⟩ := hex
  refine ⟨(d x)⁻¹ • center π x,
    ((augIdeal π).restrictScalars L).smul_mem _ (center_mem π x), ?_⟩
  rw [map_smul, hd.center_eq, smul_eq_mul, inv_mul_cancel₀ hx]

theorem first_of_kills_square (f : A →ₗ[L] L)
    (hf : ∀ z ∈ augIdeal π ^ 2, f z = 0) : First π (f.comp (center π)) := by
  intro x y
  have hmem : center π x * center π y ∈ augIdeal π ^ 2 := by
    rw [pow_two (augIdeal π)]
    exact Ideal.mul_mem_mul (center_mem _ _) (center_mem _ _)
  simp only [LinearMap.comp_apply, center_product, map_add, map_smul, smul_eq_mul, hf _ hmem]
  ring

/-- Uniqueness of the tangent direction forces every element of the
augmentation ideal to be proportional to t modulo its square. -/
theorem linear_remainder (hs : Spans π d) (ht : t ∈ augIdeal π) (hd : d t = 1)
    {x : A} (hx : x ∈ augIdeal π) : x - d x • t ∈ augIdeal π ^ 2 := by
  let z := x - d x • t
  have hz : z ∈ augIdeal π :=
    (augIdeal π).sub_mem hx (((augIdeal π).restrictScalars L).smul_mem _ ht)
  have hd0 : d z = 0 := by
    dsimp only [z]
    rw [map_sub, map_smul, hd, smul_eq_mul, mul_one, sub_self]
  by_contra h
  have hnot : z ∉ (augIdeal π ^ 2 : Ideal A).restrictScalars L := by
    rw [Submodule.restrictScalars_mem]
    exact h
  obtain ⟨f, hf, hk⟩ := Submodule.exists_le_ker_of_notMem hnot
  obtain ⟨a, ha⟩ := hs _ (first_of_kills_square f (fun _ hy => hk hy))
  have he := LinearMap.congr_fun ha z
  rw [LinearMap.comp_apply, center_of_mem hz, LinearMap.smul_apply, hd0, smul_zero] at he
  exact hf he

/-- Multiplying the two first-order remainders shows that the only term
that survives modulo the cube is the prescribed multiple of t². -/
theorem product_remainder (hs : Spans π d) (ht : t ∈ augIdeal π) (hd : d t = 1)
    {x y : A} (hx : x ∈ augIdeal π) (hy : y ∈ augIdeal π) :
    x * y - (d x * d y) • (t * t) ∈ augIdeal π ^ 3 := by
  have ht' : d x • t ∈ augIdeal π := ((augIdeal π).restrictScalars L).smul_mem _ ht
  have hxy : x * y - (d x * d y) • (t * t) =
      (x - d x • t) * y + (d x • t) * (y - d y • t) := by
    simp only [Algebra.smul_def, map_mul]
    ring
  rw [hxy, show 3 = 2 + 1 from rfl, pow_succ (augIdeal π) 2]
  exact Ideal.add_mem _ (Ideal.mul_mem_mul (linear_remainder hs ht hd hx) hy)
    (Ideal.mul_mem_mul_rev (linear_remainder hs ht hd hy) ht')

/-- A surviving square in the second graded piece gives the required
second coefficient. Centering the separating linear form kills constants. -/
theorem exists_second_of_square_notMem (hd : First π d) (hs : Spans π d)
    (ht : t ∈ augIdeal π) (hdt : d t = 1) (hne : t * t ∉ augIdeal π ^ 3) :
    ∃ e : A →ₗ[L] L, Second π d e := by
  have hnot : t * t ∉ (augIdeal π ^ 3 : Ideal A).restrictScalars L := by
    rw [Submodule.restrictScalars_mem]
    exact hne
  obtain ⟨f, hf, hk⟩ := Submodule.exists_le_ker_of_notMem hnot
  let g := (f (t * t))⁻¹ • f
  have hg : g (t * t) = 1 := inv_mul_cancel₀ hf
  have hz (z : A) (h : z ∈ augIdeal π ^ 3) : g z = 0 := by
    have h' : f z = 0 := hk h
    exact mul_eq_zero_of_right _ h'
  refine ⟨g.comp (center π), fun x y => ?_⟩
  have hxy := hz _ (product_remainder hs ht hdt (center_mem π x) (center_mem π y))
  rw [map_sub, map_smul, hg, smul_eq_mul, mul_one, hd.center_eq, hd.center_eq,
    sub_eq_zero] at hxy
  simp only [LinearMap.comp_apply, center_product, map_add, map_smul, smul_eq_mul, hxy]
  ring

/-- A stabilized power of a nilpotent ideal is zero. -/
private theorem square_zero_of_le_cube (m : Ideal A) (hn : IsNilpotent m)
    (h : m ^ 2 ≤ m ^ 3) : m ^ 2 = ⊥ := by
  have hstep : m ^ 2 = m ^ 2 * m :=
    (le_antisymm h (Ideal.pow_le_pow_right (by decide : 2 ≤ 3))).trans (pow_succ m 2)
  have hpow (i : ℕ) : m ^ 2 = m ^ 2 * m ^ i := by
    induction i with
    | zero => rw [pow_zero m, mul_one]
    | succ i ih =>
      calc
        m ^ 2 = m ^ 2 * m := hstep
        _ = (m ^ 2 * m ^ i) * m := congrArg (· * m) ih
        _ = m ^ 2 * m ^ (i + 1) := by rw [pow_succ m i, mul_assoc]
  obtain ⟨n, hzero⟩ := hn
  exact (hpow n).trans ((congrArg (m ^ 2 * ·) hzero).trans (mul_zero _))

/-- Without a nilpotence assumption, the second and third powers agree. -/
theorem square_eq_cube_of_no_second (hd : First π d) (hne : d ≠ 0) (hs : Spans π d)
    (hno : ¬ ∃ e : A →ₗ[L] L, Second π d e) : augIdeal π ^ 2 = augIdeal π ^ 3 := by
  obtain ⟨t, ht, hdt⟩ := hd.normalized hne
  have hsq : t * t ∈ augIdeal π ^ 3 := by
    by_contra ht2
    exact hno (exists_second_of_square_notMem hd hs ht hdt ht2)
  refine le_antisymm ?_ (Ideal.pow_le_pow_right (by decide : 2 ≤ 3))
  rw [pow_two (augIdeal π)]
  refine Ideal.mul_le.mpr fun x hx y hy => ?_
  have hm : (d x * d y) • (t * t) ∈ augIdeal π ^ 3 :=
    ((augIdeal π ^ 3 : Ideal A).restrictScalars L).smul_mem _ hsq
  exact ((augIdeal π ^ 3 : Ideal A).sub_mem_iff_left hm).mp
    (product_remainder hs ht hdt hx hy)

/-- With one nonzero tangent direction, failure to lift forces square zero. -/
theorem square_zero_of_no_second (hn : IsNilpotent (augIdeal π))
    (hd : First π d) (hne : d ≠ 0) (hs : Spans π d)
    (hno : ¬ ∃ e : A →ₗ[L] L, Second π d e) : augIdeal π ^ 2 = ⊥ :=
  square_zero_of_le_cube _ hn (square_eq_cube_of_no_second hd hne hs hno).le

/-- Every second coefficient sends the square of a normalized parameter to one. -/
theorem Second.normalized_square (he : Second π d e) (ht : t ∈ augIdeal π) (hdt : d t = 1) :
    e (t * t) = 1 := by
  have hz : π t = 0 := ht
  rw [he t t, hz, hdt, zero_mul, mul_one, mul_zero, zero_add, add_zero]

/-- The augmentation and a nonzero tangent prescribe arbitrary pairs. -/
theorem First.surjective (hd : First π d) (hne : d ≠ 0) :
    Function.Surjective (π.toLinearMap.prod d) := by
  obtain ⟨t, ht, hdt⟩ := hd.normalized hne
  have hz : π t = 0 := ht
  rintro ⟨a, b⟩
  refine ⟨algebraMap L A a + b • t, Prod.ext ?_ ?_⟩
  · change π (algebraMap L A a + b • t) = a
    rw [map_add, π.commutes, map_smul, hz, smul_zero, add_zero]
    rfl
  · change d (algebraMap L A a + b • t) = b
    rw [map_add, Algebra.algebraMap_eq_smul_one, map_smul, hd.one, smul_zero, zero_add,
      map_smul, hdt, smul_eq_mul, mul_one]

/-- With no second lift, the augmentation and the tangent separate elements. -/
theorem bijective_of_no_second (hn : IsNilpotent (augIdeal π))
    (hd : First π d) (hne : d ≠ 0) (hs : Spans π d)
    (hno : ¬ ∃ e : A →ₗ[L] L, Second π d e) :
    Function.Bijective (π.toLinearMap.prod d) := by
  refine ⟨LinearMap.ker_eq_bot.mp ?_, hd.surjective hne⟩
  refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
  obtain ⟨t, ht, hdt⟩ := hd.normalized hne
  have hp : π x = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hx)
  have hz : d x = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hx)
  have hr := linear_remainder hs ht hdt (x := x) hp
  rw [square_zero_of_no_second hn hd hne hs hno, hz, zero_smul, sub_zero] at hr
  exact Ideal.mem_bot.mp hr

/-- The first-order algebra map with constant coefficient π. -/
def First.jet (hd : First π d) : A →ₐ[L] DualNumber L where
  toFun x := ⟨π x, d x⟩
  map_zero' := TrivSqZeroExt.ext (map_zero π) (map_zero d)
  map_add' x y := TrivSqZeroExt.ext (map_add π x y) (map_add d x y)
  map_one' := TrivSqZeroExt.ext (map_one π) hd.one
  map_mul' x y := TrivSqZeroExt.ext (map_mul π x y) (hd x y)
  commutes' a := TrivSqZeroExt.ext (π.commutes a) (by
    change d (algebraMap L A a) = 0
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hd.one, smul_zero])

/-- The entire algebra, with its specified point and tangent, is the dual numbers. -/
def equivDualNumber (hn : IsNilpotent (augIdeal π))
    (hd : First π d) (hne : d ≠ 0) (hs : Spans π d)
    (hno : ¬ ∃ e : A →ₗ[L] L, Second π d e) : A ≃ₐ[L] DualNumber L :=
  AlgEquiv.ofBijective hd.jet (bijective_of_no_second hn hd hne hs hno)

/-- The double-point length criterion with the one-direction condition explicitly
stated. The field need not be algebraically closed, infinite, or of characteristic zero. -/
theorem finrank_eq_two (hn : IsNilpotent (augIdeal π))
    (hd : First π d) (hne : d ≠ 0) (hs : Spans π d)
    (hno : ¬ ∃ e : A →ₗ[L] L, Second π d e) : finrank L A = 2 := by
  have hr := (LinearEquiv.ofBijective _ (bijective_of_no_second hn hd hne hs hno)).finrank_eq
  rw [finrank_prod, finrank_self] at hr
  exact hr

/-- The converse only requires the nonzero tangent and dimension two. -/
theorem no_second_of_finrank_eq_two (hd : First π d) (hne : d ≠ 0) (h : finrank L A = 2) :
    ¬ ∃ e : A →ₗ[L] L, Second π d e := by
  have : FiniteDimensional L A := Module.finite_of_finrank_eq_succ h
  have hr : finrank L A = finrank L (L × L) := by rw [finrank_prod, finrank_self, h]
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mpr (hd.surjective hne)
  obtain ⟨t, ht, hdt⟩ := hd.normalized hne
  have hz : π t = 0 := ht
  have ht2 : t * t = 0 := by
    apply hi
    rw [map_zero]
    refine Prod.ext ?_ ?_
    · change π (t * t) = 0
      rw [map_mul, hz, zero_mul]
    · change d (t * t) = 0
      rw [hd t t, hz, zero_mul, mul_zero, add_zero]
  rintro ⟨e, he⟩
  have hs := he.normalized_square ht hdt
  rw [ht2, map_zero] at hs
  exact zero_ne_one hs

theorem no_second_iff_finrank_eq_two (hn : IsNilpotent (augIdeal π))
    (hd : First π d) (hne : d ≠ 0) (hs : Spans π d) :
    (¬ ∃ e : A →ₗ[L] L, Second π d e) ↔ finrank L A = 2 :=
  ⟨finrank_eq_two hn hd hne hs, no_second_of_finrank_eq_two hd hne⟩

end ThreePlane.LocalLength
