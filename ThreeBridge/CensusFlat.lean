module

public import ThreeBridge.CensusCell
public import ThreeBridge.Domains
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Exact equality is equivalent to freeness over the base stalk

Generic unramifiedness has already been derived from independent flags.
For a divisorial specialization, the only remaining issue for equality
between generic degree and special length is freeness of the finite
algebra of the entire trait. No source hypotheses enter this criterion.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open ThreePlane.Frame ThreePlane.Trait
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped Classical

/-- A finite free model of the whole pullback, including any nilpotents. -/
def FreeTrait {X Y : Scheme.{0}} (f : X ⟶ Y) (b : Y) : Prop :=
  ∃ (S : Type) (_ : CommRing S) (_ : Algebra (Ring b) S),
    Module.Finite (Ring b) S ∧ Module.Free (Ring b) S ∧ Nonempty (Chart f b S)

section Comparison

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {a : ι → Fin k → ℕ} {x : ↥(strictIndices ι n) → L} [CharZero K] [Fintype ι]
    (shape : Shape a n m) (hk : k ≤ 3)
    (positive : ∃ P, Solution (geometricCell K ι n) a m P)
    (ht : (aeval (R := K) x).ker.height = 1)

include shape hk positive ht

theorem universal_census_iff_free :
    Nat.card ↥(solutions (geometricCell K ι n) a m) =
      Nat.card ↥(solutions (cellFrame (extendCell x)) a m) +
        (if FlagBranch K a m x then 1 else 0) ↔
    FreeTrait (schubertMap K n m a) (affine_prime (aeval (R := K) x).toRingHom) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let R := CellRing K ι n
  let E := AlgebraicClosure (CellField K ι n)
  let Ω := GaugeField L ι n
  let f := schubertMap K n m a
  obtain ⟨b, _, _, _, _, _, _, _, _, hs', hg'⟩ :=
    affine_point (CellField K ι n) E (specialMap K x) (by rw [special_ker, ht])
  have hb : b = affine_prime (aeval (R := K) x).toRingHom :=
    ((point_closed b Ω).symm.trans
      (congrArg (fun v : Spec ↧Ω ⟶ Spec ↧R ↦ v (IsLocalRing.closedPoint Ω)) hs')).trans special_prime
  have inj : Function.Injective (algebraMap (Ring b) E) := by
    rw [IsScalarTower.algebraMap_eq (Ring b) (CellField K ι n) E]
    exact (algebraMap (CellField K ι n) E).injective.comp (IsFractionRing.injective _ _)
  obtain ⟨_,hy,hu⟩ := extendCell_spec x ht
  have d := divisorial_of_height_one (lift_cell hy hu)
  have he := cell_mixed_steps hu.diagonal a m
  have hs := atFlags_change he (special_rows K x a m)
  have hg := generic_rows K n m a
  have hn := (geometric_cell_finite K shape).2
  rw [← hs'] at hs
  rw [← hg'] at hg hn
  have eq : solutions (cellFrame (extendCell x)) a m = solutions (mixed _ hu.diagonal) a m :=
    Set.ext fun _ => solution_change he
  have w := positive_geometric shape positive
  unfold FlagBranch
  rw [eq, ← hb, ← hs']
  constructor
  · intro hc
    have := isFinite_stalk_of_finite_lifts f b (L := Ω) (finiteLifts hs shape w d hk)
    obtain ⟨S, _, _, fin, ⟨C⟩⟩ := Trait.affine f b
    exact ⟨S, inferInstance, inferInstance, fin,
      ((chart_census_iff C inj shape w d hk hs hg).mp hc).1, ⟨C⟩⟩
  rintro ⟨S, _, _, fin, free, ⟨C⟩⟩
  exact (chart_census_iff C inj shape w d hk hs hg).mpr ⟨free,hn⟩

theorem cell_census_iff_free [IsAlgClosed L] :
    Nat.card ↥(solutions (geometricCell K ι n) a m) =
      Nat.card ↥(solutions (cellFrame (cellOver L x)) a m) +
        (if Branch (schubertMap K n m a)
            (Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom)) then 1 else 0) ↔
    FreeTrait (schubertMap K n m a) (affine_prime (aeval (R := K) x).toRingHom) := by
  obtain ⟨⟨e⟩,hb⟩ := cell_specialization shape hk positive ht
  rw [Nat.card_congr e, hb]
  exact universal_census_iff_free shape hk positive ht

/-- In particular any strict drop already forces freeness over the trait. -/
theorem free_of_card_lt
    (drop : Nat.card ↥(solutions (cellFrame (extendCell x)) a m) <
      Nat.card ↥(solutions (geometricCell K ι n) a m)) :
    FreeTrait (schubertMap K n m a) (affine_prime (aeval (R := K) x).toRingHom) := by
  obtain ⟨hb,he⟩ := flagBranch_of_card_lt shape hk positive ht drop
  apply (universal_census_iff_free shape hk positive ht).mp
  rw [ite_eq_left hb, he]

end Comparison

section FullTrait

variable {K ι : Type} [Field K] [CharZero K] [Fintype ι] {n k m : ℕ}
    {a : ι → Fin k → ℕ} (shape : Shape a n m) (hk : k ≤ 3)
    (positive : ∃ P, Solution (geometricCell K ι n) a m P)
    (b : Spec ↧(CellRing K ι n)) (ht : b.asIdeal.height = 1)

include shape hk positive ht

/-- Construct a finite free model at any height-one scheme point, using
the residue field itself to choose the cell coordinates. -/
theorem incidence_free_trait : FreeTrait (schubertMap K n m a) b := by
  let p : PrimeSpectrum (CellRing K ι n) := b
  have : b.asIdeal.IsPrime := p.isPrime
  let f := IsScalarTower.toAlgHom K (CellRing K ι n) b.asIdeal.ResidueField
  let x := f ∘ X
  have he : (aeval (R := K) x).toRingHom = algebraMap (CellRing K ι n) b.asIdeal.ResidueField :=
    congrArg AlgHom.toRingHom (aeval_unique f).symm
  have hb : affine_prime (aeval (R := K) x).toRingHom = b := by
    apply PrimeSpectrum.ext
    rw [affine_prime_ideal, he, Ideal.ker_algebraMap_residueField]
  have hx : (aeval (R := K) x).ker.height = 1 := by
    rw [he, Ideal.ker_algebraMap_residueField, ht]
  have param := schubert_parametrized shape positive b ht
  rw [← hb] at param ⊢
  exact (universal_census_iff_free shape hk positive hx).mp
    (parameter_census shape hk positive hx param)

/-- The same algebra is a normal domain. -/
theorem incidence_normal_trait :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra (Ring b) S),
      Module.Finite (Ring b) S ∧ Module.Free (Ring b) S ∧ IsDomain S ∧
        IsIntegrallyClosed S ∧ Nonempty (Chart (schubertMap K n m a) b S) := by
  obtain ⟨S,_,_,fin,free,⟨C⟩⟩ := incidence_free_trait shape hk positive b ht
  obtain ⟨D,_,_,_,j,r,over,fac⟩ := schubert_parametrized shape positive b ht
  obtain ⟨dom,normal⟩ := C.normal_of_family j r over fac
  exact ⟨S,inferInstance,inferInstance,fin,free,dom,normal,⟨C⟩⟩

/-- Every total-space stalk over the divisor is integrally closed. -/
theorem incidence_normal_over (z : SchubertIncidence K n m a) (hz : schubertMap K n m a z = b) :
    IsIntegrallyClosed ((SchubertIncidence K n m a).presheaf.stalk z) := by
  obtain ⟨S,_,_,_,_,_,_,⟨C⟩⟩ := incidence_normal_trait shape hk positive b ht
  exact C.normal_on_fiber z hz

theorem incidence_domain_over (z : SchubertIncidence K n m a) (hz : schubertMap K n m a z = b) :
    IsDomain ((SchubertIncidence K n m a).presheaf.stalk z) := by
  obtain ⟨S,_,_,_,_,dom,_,⟨C⟩⟩ := incidence_normal_trait shape hk positive b ht
  obtain ⟨t,rfl⟩ := C.onto z (by rw [hz])
  have : IsIntegral (Spec ↧S) := (affine_isIntegral_iff ↧S).mpr dom
  exact Function.Injective.isDomain (C.j.stalkMap t).hom
    (ConcreteCategory.bijective_of_isIso _).1

open CategoryTheory.Limits in
/-- The actual schematic pullback is integral and its projection is finite flat. -/
theorem incidence_finite_flat :
    IsIntegral (pullback (schubertMap K n m a) ((Spec ↧(CellRing K ι n)).fromSpecStalk b)) ∧
    IsFinite (pullback.snd (schubertMap K n m a) ((Spec ↧(CellRing K ι n)).fromSpecStalk b)) ∧
    Flat (pullback.snd (schubertMap K n m a) ((Spec ↧(CellRing K ι n)).fromSpecStalk b)) := by
  obtain ⟨S,_,_,fin,free,dom,_,⟨C⟩⟩ := incidence_normal_trait shape hk positive b ht
  have : IsIntegral (Spec ↧S) := (affine_isIntegral_iff ↧S).mpr dom
  let g := Spec.map (CommRingCat.ofHom (algebraMap (Ring b) S))
  have : IsFinite g := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr fin)
  have : Flat g := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have he : C.pb.isoPullback.inv ≫ g =
      pullback.snd (schubertMap K n m a) ((Spec ↧(CellRing K ι n)).fromSpecStalk b) := by
    exact C.pb.isoPullback.inv_comp_eq.mpr C.pb.isoPullback_hom_snd.symm
  rw [← he]
  exact ⟨IsIntegral.of_isIso C.pb.isoPullback.hom, inferInstance, inferInstance⟩

end FullTrait
end ThreePlane.Bridge
