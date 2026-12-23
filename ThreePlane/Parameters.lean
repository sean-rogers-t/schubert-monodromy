module

public import Mathlib.RingTheory.Smooth.Field
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Rank of coordinate derivatives over a field of characteristic zero

The derivations act on L, even when the visible coordinates generate a
proper subfield. Prescribe values on independent elements via formal
smoothness and dual numbers. Separability identifies the kernel on a
transcendence basis. This computes the image dimension for finite families.
-/

@[expose] public section
noncomputable section
namespace ThreePlane

open Module
variable {K L J : Type*} [Field K] [Field L] [Algebra K L]

private theorem smooth_field (K L : Type*) [Field K] [Field L] [Algebra K L]
    [CharZero K] : Algebra.FormallySmooth K L := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K L
  have := Algebra.charZero_of_charZero K L
  have := hs.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1

open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem smooth_over_adjoin [CharZero K] (s : Set L) :
    Algebra.FormallySmooth (Algebra.adjoin K s) L := by
  have := Algebra.charZero_of_charZero K L
  have : Algebra.FormallySmooth (Algebra.adjoin K s) (IntermediateField.adjoin K s) :=
    .of_isLocalization (nonZeroDivisors _)
  have := smooth_field (IntermediateField.adjoin K s) L
  exact .comp _ (IntermediateField.adjoin K s) _

private theorem lift_snd (s : L →ₐ[K] TrivSqZeroExt L L) (hs : ∀ x, (s x).fst = x) :
    ∃ D : Derivation K L L, ∀ x, D x = (s x).snd := by
  let D : Derivation K L L := {
    toFun x := (s x).snd
    map_add' x y := by rw [map_add, TrivSqZeroExt.snd_add]
    map_smul' r x := by rw [map_smul, TrivSqZeroExt.snd_smul]; rfl
    map_one_eq_zero' := by change (s 1).snd = 0; rw [map_one]; rfl
    leibniz' a b := by
      change (s (a * b)).snd = a • (s b).snd + b • (s a).snd
      rw [map_mul, TrivSqZeroExt.snd_mul, hs, hs, op_smul_eq_smul] }
  exact ⟨D, fun _ => rfl⟩

/-- An infinitesimal perturbation of the inclusion A → L extends to L
when L is formally smooth over A. Give the dual numbers the perturbed
A-algebra structure before lifting the identity. -/
private theorem extend_dual (A : Subalgebra K L)
    [Algebra.FormallySmooth A L] (f : A →ₐ[K] TrivSqZeroExt L L)
    (hf : ∀ a, (f a).fst = (a : L)) :
    ∃ D : Derivation K L L, ∀ a : A, D a = (f a).snd := by
  let alg : Algebra A (TrivSqZeroExt L L) := f.toRingHom.toAlgebra
  let g : TrivSqZeroExt L L →ₐ[A] L :=
    { (TrivSqZeroExt.fstHom K L L).toRingHom with commutes' := hf }
  have hg : Function.Surjective g := TrivSqZeroExt.fst_surjective
  have hk : IsNilpotent (RingHom.ker (g : TrivSqZeroExt L L →+* L)) := by
    refine ⟨2, ?_⟩
    change (RingHom.ker (g : TrivSqZeroExt L L →+* L)) ^ 2 = ⊥
    refine (pow_two (RingHom.ker (g : TrivSqZeroExt L L →+* L))).trans (eq_bot_iff.mpr ?_)
    refine Ideal.mul_le.mpr fun x hx y hy => Ideal.mem_bot.mpr ?_
    have hx' : x.fst = 0 := hx
    have hy' : y.fst = 0 := hy
    exact TrivSqZeroExt.ext (by simp [hx', hy']) (by simp [hx', hy'])
  let h := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A L) g hg hk
  have hh : ∀ a : A, h a = f a := fun a => h.commutes a
  let s : L →ₐ[K] TrivSqZeroExt L L := { h.toRingHom with
    commutes' := fun k => (hh (algebraMap K A k)).trans (f.commutes k) }
  have hs (x : L) : (s x).fst = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id A L) g hg hk x
  obtain ⟨D, hD⟩ := lift_snd s hs
  exact ⟨D, fun a => (hD a).trans (congrArg TrivSqZeroExt.snd (hh a))⟩

variable (K) in
/-- First-order changes of the recorded field elements, under all K-derivations. -/
def parameterMap (x : J → L) : Derivation K L L →ₗ[L] (J → L) where
  toFun D j := D (x j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem parameterMap_apply (x : J → L) (D : Derivation K L L) (j : J) :
    parameterMap K x D j = D (x j) := rfl

/-- In characteristic zero the values on algebraically independent
elements can be prescribed arbitrarily, even in a larger field. -/
theorem parameterMap_surjective [CharZero K] {x : J → L}
    (hx : AlgebraicIndependent K x) : Function.Surjective (parameterMap K x) := by
  intro y
  let v : J → TrivSqZeroExt L L := fun j => ⟨x j, y j⟩
  let f : Algebra.adjoin K (Set.range x) →ₐ[K] TrivSqZeroExt L L :=
    (MvPolynomial.aeval v).comp hx.repr
  have hf (a : Algebra.adjoin K (Set.range x)) : (f a).fst = (a : L) := by
    change ((TrivSqZeroExt.fstHom K L L).comp (MvPolynomial.aeval v)) (hx.repr a) = _
    rw [MvPolynomial.comp_aeval]
    exact hx.aeval_repr a
  have := smooth_over_adjoin (K := K) (Set.range x)
  obtain ⟨D, hD⟩ := extend_dual _ f hf
  refine ⟨D, funext fun j => ?_⟩
  let a := hx.aevalEquiv (MvPolynomial.X j)
  have ha : (a : L) = x j := MvPolynomial.aeval_X x j
  have hfa : f a = v j := by
    change MvPolynomial.aeval v (hx.aevalEquiv.symm (hx.aevalEquiv (MvPolynomial.X j))) = _
    rw [AlgEquiv.symm_apply_apply, MvPolynomial.aeval_X]
  rw [parameterMap_apply, ← ha, hD, hfa]
  rfl

private theorem vanishes_adjoin {M : Type*} [AddCommGroup M] [Module K M] [Module L M]
    (D : Derivation K L M) {x : J → L} (hx : ∀ j, D (x j) = 0)
    (z : L) (hz : z ∈ IntermediateField.adjoin K (Set.range x)) : D z = 0 := by
  refine IntermediateField.adjoin_induction K (motive := fun t _ => D t = 0)
    ?_ D.map_algebraMap ?_ ?_ ?_ hz
  · rintro _ ⟨j, rfl⟩
    exact hx j
  · intro a b _ _ ha hb
    rw [map_add, ha, hb, add_zero]
  · intro a _ ha
    rw [D.leibniz_inv, ha, smul_zero]
  · intro a b _ _ ha hb
    rw [D.leibniz, ha, hb, smul_zero, smul_zero, add_zero]

/-- A coordinate velocity vanishes exactly when the derivation kills the
whole intermediate field generated by those coordinates. -/
theorem parameterMap_mem_ker_iff (x : J → L) (D : Derivation K L L) :
    D ∈ (parameterMap K x).ker ↔
      ∀ z ∈ IntermediateField.adjoin K (Set.range x), D z = 0 := by
  rw [LinearMap.mem_ker]
  exact ⟨fun h => vanishes_adjoin D (x := x) (congrFun h), fun h => funext fun j =>
    h _ (IntermediateField.subset_adjoin K _ (Set.mem_range_self j))⟩

private theorem vanishes_basis [CharZero K]
    {E : Type*} [Field E] [Algebra K E] [Algebra E L] [IsScalarTower K E L]
    (D : Derivation K E L) {x : J → E} (hx : IsTranscendenceBasis K x)
    (h : ∀ j, D (x j) = 0) (z : E) : D z = 0 := by
  let S := IntermediateField.adjoin K (Set.range x)
  have hS (u : S) : D u = 0 := vanishes_adjoin D h u u.property
  let d : Derivation S E L := {
    toFun := D
    map_add' := map_add D
    map_smul' a b := by
      change D ((a : E) * b) = a • D b
      rw [D.leibniz, hS, smul_zero, add_zero]
      rfl
    map_one_eq_zero' := D.map_one_eq_zero
    leibniz' := D.leibniz }
  have := Algebra.charZero_of_charZero K E
  have := hx.isAlgebraic_field
  have := Algebra.FormallyUnramified.of_isSeparable S E
  have : Subsingleton (Derivation S E L) :=
    (KaehlerDifferential.linearMapEquivDerivation S E).surjective.subsingleton
  exact Derivation.congr_fun (Subsingleton.elim d 0) z

variable {I : Type*}

/-- Testing the derivation on any transcendence basis of the recorded
subfield gives exactly the same kernel as testing all recorded coordinates. -/
theorem parameterMap_ker_basis [CharZero K] (x : J → L) {E : IntermediateField K L}
    (hE : E = IntermediateField.adjoin K (Set.range x))
    {b : I → E} (hb : IsTranscendenceBasis K b) :
    (parameterMap K x).ker = (parameterMap K (E.val ∘ b)).ker := by
  apply Submodule.ext
  intro D
  rw [parameterMap_mem_ker_iff, LinearMap.mem_ker]
  constructor
  · intro h
    exact funext fun i => h _ (by rw [← hE]; exact (b i).property)
  · intro h z hz
    rw [← hE] at hz
    exact vanishes_basis (D.compAlgebraMap E) hb (congrFun h) ⟨z, hz⟩

/-- A basis of the recorded subfield counts independent coordinate velocities.
The derivations act on the full extension, with no algebraicity over E required. -/
theorem parameterMap_finrank_basis [CharZero K] (x : J → L) {E : IntermediateField K L}
    (hE : E = IntermediateField.adjoin K (Set.range x))
    [Fintype I] {b : I → E} (hb : IsTranscendenceBasis K b) :
    finrank L (parameterMap K x).range = Fintype.card I := by
  have hi : AlgebraicIndependent K (E.val ∘ b) :=
    hb.1.map (f := E.val) (Subtype.val_injective.injOn)
  rw [← (parameterMap K x).quotKerEquivRange.finrank_eq, parameterMap_ker_basis x hE hb,
    (parameterMap K (E.val ∘ b)).quotKerEquivRange.finrank_eq,
    LinearMap.range_eq_top.mpr (parameterMap_surjective hi), finrank_top, finrank_pi]

variable (K) in
/-- The row rank of rational coordinate derivatives equals the transcendence
degree of the subfield generated by the coordinates. The equality in cardinals
also proves that the transcendence degree is finite. -/
theorem parameterMap_trdeg [CharZero K] [Finite J] (x : J → L) :
    (finrank L (parameterMap K x).range : Cardinal) =
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range x)) := by
  let E := IntermediateField.adjoin K (Set.range x)
  let y : J → E := fun j => ⟨x j, IntermediateField.subset_adjoin K _ (Set.mem_range_self j)⟩
  have hy : IntermediateField.adjoin K (Set.range y) = ⊤ := by
    apply IntermediateField.map_injective E.val
    rw [IntermediateField.adjoin_map, ← Set.range_comp, IntermediateField.map_top,
      IntermediateField.fieldRange_val]
    rfl
  have : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range y)) E := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hy]
    infer_instance
  obtain ⟨s, hs, hb⟩ := exists_isTranscendenceBasis_subset (R := K) (Set.range y)
  let _ : Fintype s := ((Set.finite_range y).subset hs).fintype
  rw [parameterMap_finrank_basis x (E := E) rfl hb, ← Cardinal.mk_fintype]
  exact hb.cardinalMk_eq_trdeg

variable (K) in
/-- Natural-number form of the rank formula. -/
theorem parameterMap_finrank [CharZero K] [Finite J] (x : J → L) :
    finrank L (parameterMap K x).range =
      (Algebra.trdeg K (IntermediateField.adjoin K (Set.range x))).toNat := by
  rw [← parameterMap_trdeg K x, Cardinal.toNat_natCast]

/-- Any linear encoding with the same zero velocities has the same rank. -/
theorem finrank_of_parameterMap_ker [CharZero K] [Finite J]
    {W : Type*} [AddCommGroup W] [Module L W] (x : J → L)
    {f : Derivation K L L →ₗ[L] W} (hf : f.ker = (parameterMap K x).ker) :
    finrank L f.range = (Algebra.trdeg K (IntermediateField.adjoin K (Set.range x))).toNat := by
  rw [← f.quotKerEquivRange.finrank_eq, hf, (parameterMap K x).quotKerEquivRange.finrank_eq,
    parameterMap_finrank]

/-- Lower bound from any algebraically independent selection of the entries. -/
theorem parameterMap_lower_bound [CharZero K] [Finite J] [Fintype I]
    (x : J → L) (u : I → J) (hi : AlgebraicIndependent K (x ∘ u)) :
    Fintype.card I ≤ finrank L (parameterMap K x).range := by
  let p := (LinearMap.funLeft L L u).comp (parameterMap K x).range.subtype
  have hp : Function.Surjective p := by
    intro y
    obtain ⟨D, hD⟩ := parameterMap_surjective hi y
    exact ⟨(parameterMap K x).rangeRestrict D, hD⟩
  rw [← finrank_pi L]
  exact LinearMap.finrank_le_finrank_of_surjective hp

/-- If all field generators are recorded, the velocity determines the derivation. -/
theorem parameterMap_injective_of_adjoin_eq_top {x : J → L}
    (h : IntermediateField.adjoin K (Set.range x) = ⊤) :
    Function.Injective (parameterMap K x) := by
  apply LinearMap.ker_eq_bot.mp
  refine (Submodule.eq_bot_iff _).mpr fun D hD => ?_
  apply Derivation.ext
  intro z
  exact (parameterMap_mem_ker_iff x D).mp hD z (by rw [h]; exact IntermediateField.mem_top)

/-- For a generating family the dimension is the transcendence degree of L. -/
theorem parameterMap_finrank_of_adjoin_eq_top [CharZero K] [Finite J] {x : J → L}
    (h : IntermediateField.adjoin K (Set.range x) = ⊤) :
    finrank L (parameterMap K x).range = (Algebra.trdeg K L).toNat := by
  rw [parameterMap_finrank, h, (IntermediateField.topEquiv (F := K) (E := L)).trdeg_eq]

end ThreePlane
