module

public import ThreeGlobal.BranchForgetModel

/-!
# Inertia detected on a partial field

A reduction on a valuation ring detects inertia on the algebraic part
of its fraction field. Absolute inertia can be chosen to realize this
action even when the ambient field is larger than that fraction field.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

namespace Branch

open ThreePlane.Place ThreePlane.Trait ThreePlane.Cover ThreePlane.Pair
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped IntermediateField.algebraAdjoinAdjoin

variable {A R F L Ω : Type} [CommRing A] [CommRing R] [Field F] [Field L] [Field Ω]
    [Algebra A F] [Algebra F L] [Algebra A L] [IsScalarTower A F L]
    [Algebra A Ω] [Algebra A R]

theorem mem_model (j : R →ₐ[A] L) (hj : Function.Injective j)
    (total : ∀ a b : R, a ∣ b ∨ b ∣ a)
    {z : L} (hz : _root_.IsIntegral A z) (hm : z ∈ Subfield.closure (Set.range j)) :
    z ∈ j.range := by
  obtain ⟨x,hx,y,hy,rfl⟩ := Subfield.mem_closure_iff.mp hm
  have le : Subring.closure (Set.range j) ≤ j.toRingHom.range :=
    Subring.closure_le.mpr (fun _ h => h)
  obtain ⟨a,rfl⟩ := le hx
  obtain ⟨b,rfl⟩ := le hy
  change _root_.IsIntegral A (j a / j b) at hz
  change j a / j b ∈ j.range
  by_cases hb : j b = 0
  · rw [hb, div_zero]; exact j.range.zero_mem
  rcases total b a with ⟨c,e⟩ | ⟨c,e⟩
  · exact ⟨c,(eq_div_iff hb).mpr (by rw [e,map_mul,mul_comm]; rfl)⟩
  let : Algebra R L := j.toRingHom.toAlgebra
  have : IsScalarTower A R L := IsScalarTower.of_algebraMap_eq fun a => (j.commutes a).symm
  let T := integralClosure R L
  have : FaithfulSMul R T := (faithfulSMul_iff_algebraMap_injective R T).mpr (fun _ _ e =>
    hj (congrArg Subtype.val e))
  let u : T := ⟨_,hz.tower_top⟩
  have eq : algebraMap R T c * u = 1 := by
    apply Subtype.ext
    change j c * (j a / j b) = 1
    rw [← mul_div_assoc, mul_comm, ← map_mul, ← e, div_self hb]
  have hu : IsUnit c := (isUnit_map_iff (algebraMap R T) c).mp (IsUnit.of_mul_eq_one u eq)
  obtain ⟨v,rfl⟩ := hu
  refine ⟨↑v⁻¹,(eq_div_iff hb).mpr ?_⟩
  change j ↑v⁻¹ * j b = j a
  rw [← map_mul, e, mul_comm, mul_assoc, Units.mul_inv, mul_one]

theorem reduction_extension [IsAlgClosed Ω] (j : R →ₐ[A] L) (hj : Function.Injective j)
    (w : R →ₐ[A] Ω) :
    ∃ ψ : integralClosure A L →ₐ[A] Ω,
      ∀ (z : integralClosure A L) (r : R), z.val = j r → ψ z = w r := by
  let : Algebra R L := j.toRingHom.toAlgebra
  have : IsScalarTower A R L := IsScalarTower.of_algebraMap_eq fun a => (j.commutes a).symm
  let T := integralClosure R L
  have : FaithfulSMul R T := (faithfulSMul_iff_algebraMap_injective R T).mpr (fun _ _ e =>
    hj (congrArg Subtype.val e))
  obtain ⟨p,hp⟩ := Schubert.Inertia.lift T w.toRingHom
  let i : integralClosure A L →ₐ[A] T := {
    toFun := fun z => ⟨z.val, (_root_.IsIntegral.tower_top (A := R) z.property)⟩
    map_one' := rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl
    commutes' := fun _ => rfl }
  have ep (z : integralClosure A L) (r : R) (e : z.val = j r) : p (i z) = w r := by
    rw [show i z = algebraMap R T r from Subtype.ext e]
    exact hp r
  exact ⟨{toRingHom := p.comp i.toRingHom
          commutes' := fun a => (ep _ _ (j.commutes a).symm).trans (w.commutes a)},ep⟩

theorem inertial_partial [IsDomain A] [IsFractionRing A F]
    [CharZero F] [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosed L]
    (j : R →ₐ[A] L) (hj : Function.Injective j) (total : ∀ a b : R, a ∣ b ∨ b ∣ a)
    (w : R →ₐ[A] Ω) {σ : L ≃ₐ[F] L}
    (lift : ∀ z : R, ∃ y : R, j y = σ (j z) ∧ w y = w z) :
    ∃ (τ : L ≃ₐ[F] L) (ψ : integralClosure A L →ₐ[A] Ω),
      Inertial ψ τ ∧ ∀ z ∈ Subfield.closure (Set.range j), IsAlgebraic F z → τ z = σ z := by
  obtain ⟨ψ,hψ⟩ := reduction_extension j hj w
  let E := algebraicClosure F L
  let D := Subfield.closure (Set.range j)
  have hd (z : F) : algebraMap F L z ∈ D := by
    obtain ⟨a,b,_,e⟩ := IsFractionRing.div_surjective A z
    rw [← e,map_div₀,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
    exact D.div_mem (Subfield.subset_closure ⟨_,j.commutes a⟩)
      (Subfield.subset_closure ⟨_,j.commutes b⟩)
  let M : IntermediateField F E := {
    D.comap (E.val.toRingHom : E →+* L) with
    algebraMap_mem' := fun z => hd z }
  have : IsGalois F E := IsAlgClosure.isGalois F E
  let : Algebra A E := Algebra.compHom E (algebraMap A F)
  have : IsScalarTower A F E := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A E L := IsScalarTower.to₁₃₄ A F E L
  let v := (E.val.restrictScalars A).mapIntegralClosure
  let u := AlgEquiv.restrictNormalHom E σ
  obtain ⟨s,hs,es⟩ := lift_inertial M (ψ.comp v) u (by
    intro x hx
    obtain ⟨a,ha⟩ := mem_model j hj total (z := (v x).val) (v x).property hx
    change j a = (v x).val at ha
    obtain ⟨b,hb,eb⟩ := lift a
    have h : (v (onIntegral u x)).val = j b := by
      rw [hb, ha]
      exact AlgEquiv.restrictNormalHom_apply E σ x.val
    exact (hψ _ _ h).trans (eb.trans (hψ _ _ ha.symm).symm))
  obtain ⟨τ,hτ⟩ := extend (L := L) s
  refine ⟨τ,ψ,?_,?_⟩
  · intro x y hy
    let a : E := ⟨x.val,mem_algebraicClosure_iff.mpr
      (_root_.IsIntegral.tower_top (A := F) x.property).isAlgebraic⟩
    have ia : _root_.IsIntegral A a :=
      (isIntegral_algHom_iff (E.val.restrictScalars A) E.val.injective).mp x.property
    let x' : integralClosure A E := ⟨a,ia⟩
    have ey : v (onIntegral s x') = y := Subtype.ext ((hτ a).symm.trans hy.symm)
    rw [← ey]
    exact hs x' (onIntegral s x') rfl
  intro z hz hal
  let a : E := ⟨z,mem_algebraicClosure_iff.mpr hal⟩
  exact (hτ a).trans ((congrArg E.val (es a hz)).trans
    (AlgEquiv.restrictNormalHom_apply E σ a))

variable {K I E : Type} [Field K] [Field E] [Algebra K E] [Algebra K L] [Algebra K R]
    [CharZero K] [IsAlgClosed L]

theorem inertiaAt_of_partial [Fintype I] {x : I → L} (hi : AlgebraicIndependent K x)
    (j : R →ₐ[K] L) (hj : Function.Injective j)
    (total : ∀ a b : R, a ∣ b ∨ b ∣ a) (ρ : R →ₐ[K] E) [IsLocalHom ρ]
    (u : I → R) (ex : j ∘ u = x) (ht : (entryIdeal K (ρ ∘ u)).height = 1)
    {σ : L ≃ₐ[coordField K x] L}
    (lift : ∀ z : R, ∃ y : R, j y = σ (j z) ∧ ρ y = ρ z) :
    ∃ τ ∈ inertiaAt K x (ρ ∘ u), ∀ z ∈ Subfield.closure (Set.range j),
      IsAlgebraic (coordField K x) z → τ z = σ z := by
  let F := coordField K x
  let A := MvPolynomial I K
  let : Algebra A F := (aeval (R := K) (fieldEntries K x)).toRingHom.toAlgebra
  let : Algebra A L := (aeval (R := K) x).toRingHom.toAlgebra
  have : IsFractionRing A F := coordinate_fraction hi
  have : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq fun p =>
    DFunLike.congr_fun (comp_aeval (fieldEntries K x) F.val).symm p
  let y := (aeval (R := K) (ρ ∘ u)).toRingHom
  let b := affine_prime y
  obtain ⟨_, _, hf, hs, hg⟩ := affine_generic F L b
  obtain ⟨_, hl, he⟩ := affine_special y
  have g := germ_point hg
  have h := germ_point he
  have : IsLocalHom ρ.toRingHom := ⟨fun z => (isUnit_map_iff ρ z).mp⟩
  obtain ⟨l, hl₁, hl₂⟩ := germ_lift (b := b) (u := algebraMap (Ring b) E)
    (v := (aeval (R := K) u).toRingHom) ρ.toRingHom (by
      rw [h]
      exact congrArg AlgHom.toRingHom (comp_aeval u ρ))
  have he' : j.toRingHom.comp l = algebraMap (Ring b) L := by
    apply germ_ext
    rw [RingHom.comp_assoc, hl₁, g]
    exact congrArg AlgHom.toRingHom ((comp_aeval u j).trans (congrArg (aeval (R := K)) ex))
  let : Algebra (Ring b) R := l.toAlgebra
  let j' : R →ₐ[Ring b] L := { j.toRingHom with commutes' := DFunLike.congr_fun he' }
  let ρ' : R →ₐ[Ring b] E := { ρ.toRingHom with commutes' := DFunLike.congr_fun hl₂ }
  let Ω := AlgebraicClosure E
  have : CharZero E := Algebra.charZero_of_charZero K E
  have : IsLocalHom (algebraMap (Ring b) Ω) := by
    rw [IsScalarTower.algebraMap_eq (Ring b) E Ω]
    infer_instance
  let e := IsScalarTower.toAlgHom (Ring b) E Ω
  have ht' : b.asIdeal.height = 1 := by rw [affine_prime_ideal]; exact ht
  have : IsDiscreteValuationRing (Ring b) := affine_dvr b ht'
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨τ,ψ,hψ,eq⟩ := inertial_partial (σ := σ) j' hj total (e.comp ρ') (by
    intro z
    obtain ⟨a,ha,ea⟩ := lift z
    exact ⟨a,ha,congrArg e ea⟩)
  refine ⟨τ,⟨ht', inferInstance, inferInstance, hf, hs, hg, Ω, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ψ, hψ⟩,eq⟩

end Branch

end ThreePlane.Exchange
