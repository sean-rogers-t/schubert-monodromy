module

public import Schubert.QuotientPointsLinear
import all Mathlib.RingTheory.Grassmannian

@[expose] public section

/-! # Points of a quotient Grassmannian after arbitrary scalar extension

Start with a finite generating family for M, written as a surjection from
a finite free coordinate space. Right exactness identifies the relations
after every base change. The naturality proof uses the actual map of
Mathlib's Grassmannian functor.
-/

noncomputable section
namespace Schubert.Atlas
open Module Descent TensorProduct AlgebraTensorModule

universe u
variable {R M α β : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Fintype α] [Fintype β] (f : ((α → R) × (β → R)) →ₗ[R] M)
  (hf : Function.Surjective f) (n : ℕ)

section Scalar
variable (A : Type*) [CommRing A] [Algebra R A]

def quotientFrame : ((α → A) × (β → A)) →ₗ[A] (A ⊗[R] M) := by
  classical
  exact (f.baseChange A).comp (ambientTensor R A α β).symm.toLinearMap

include hf in
theorem quotientFrame_surjective : Function.Surjective (quotientFrame f A) := by
  classical
  exact (LinearMap.baseChange_surjective A hf).comp (ambientTensor R A α β).symm.surjective

theorem quotientFrame_apply (x : (α → R) × (β → R)) :
    quotientFrame f A (mapAmbient (algebraMap R A) x) = 1 ⊗ₜ[R] f x := by
  classical
  rw [← ambientTensor_one,quotientFrame,LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply,LinearMap.baseChange_tmul]

include hf in
theorem quotientFrame_ker :
    (quotientFrame f A).ker =
      Submodule.span A (mapAmbient (α:=α) (β:=β) (algebraMap R A) '' (f.ker : Set _)) := by
  classical
  have h : (f.baseChange A).ker = f.ker.baseChange A := by
    apply Submodule.restrictScalars_injective R A _
    exact (lTensor_exact A f.exact_subtype_ker_map hf).linearMap_ker_eq
  rw [quotientFrame,LinearMap.ker_comp,h,Submodule.comap_equiv_eq_map_symm,
    LinearEquiv.symm_symm,Submodule.baseChange_eq_span,Submodule.map_span]
  apply congrArg (Submodule.span A)
  change (ambientTensor R A α β) '' ((TensorProduct.mk R A _ 1) '' (f.ker : Set _)) = _
  rw [Set.image_image]
  exact congrArg (fun g => g '' (f.ker : Set _)) (funext (ambientTensor_one R A α β))

def quotientPoints (hf : Function.Surjective f) (n : ℕ) (A : Type*) [CommRing A] [Algebra R A] :
    Grassmannian A (A ⊗[R] M) n ≃ {P : Plane A α β n //
      ∀ x, f x = 0 → mapAmbient (algebraMap R A) x ∈ P.toSubmodule} := by
  let q := quotientFrame f A
  let hq := quotientFrame_surjective f hf A
  let t := fun N : Grassmannian A (A ⊗[R] M) n => pullGrass q hq N
  have ok (N : Grassmannian A (A ⊗[R] M) n) (x) (hx : f x = 0) :
      mapAmbient (algebraMap R A) x ∈ (t N).toSubmodule := by
    rw [show (t N).toSubmodule = _ from pullGrass_submodule q hq N, Submodule.mem_comap,
      show q = quotientFrame f A from rfl, quotientFrame_apply, hx, tmul_zero]
    exact N.toSubmodule.zero_mem
  refine Equiv.ofBijective (fun N => ⟨t N,ok N⟩) ⟨?_,?_⟩
  · intro N P eq
    exact pullGrass_injective q hq (congrArg Subtype.val eq)
  · rintro ⟨P,hP⟩
    have h : q.ker ≤ P.toSubmodule := by
      rw [show q = quotientFrame f A from rfl,quotientFrame_ker f hf]
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,rfl⟩
      exact hP x hx
    obtain ⟨N,e⟩ := pullGrass_range q hq P h
    exact ⟨N,Subtype.ext e⟩

theorem quotientPoints_submodule (hf : Function.Surjective f) (n : ℕ)
    (A : Type*) [CommRing A] [Algebra R A] (N : Grassmannian A (A ⊗[R] M) n) :
    (quotientPoints f hf n A N).val.toSubmodule = N.toSubmodule.comap (quotientFrame f A) :=
  pullGrass_submodule _ (quotientFrame_surjective f hf A) N

end Scalar

section Change
variable {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

theorem quotientFrame_change [Algebra A B] [IsScalarTower R A B] (x : (α → A) × (β → A)) :
    quotientFrame f B (mapAmbient (algebraMap A B) x) =
      cancelBaseChange R A B B M (1 ⊗ₜ[A] quotientFrame f A x) := by
  classical
  obtain ⟨t,rfl⟩ := (ambientTensor R A α β).surjective x
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    have ha (v w : (α → A) × (β → A)) : mapAmbient (algebraMap A B) (v + w) =
        mapAmbient (algebraMap A B) v + mapAmbient (algebraMap A B) w :=
      Prod.ext (funext fun _ => map_add _ _ _) (funext fun _ => map_add _ _ _)
    rw [map_add,ha,map_add,hx,hy,map_add,tmul_add,map_add]
  | tmul a v =>
    have hs : mapAmbient (algebraMap A B) (a • mapAmbient (algebraMap R A) v) =
        (algebraMap A B a) • mapAmbient (algebraMap R B) v := by
      apply Prod.ext <;> funext i <;>
        simp [mapAmbient, smul_eq_mul, IsScalarTower.algebraMap_apply R A B] <;> rw [Algebra.smul_def]
    have e : a ⊗ₜ[R] v = a • ((1 : A) ⊗ₜ[R] v) := by rw [smul_tmul',smul_eq_mul,mul_one]
    rw [e,map_smul,ambientTensor_one,hs,map_smul,quotientFrame_apply,
      map_smul,quotientFrame_apply,smul_tmul',smul_eq_mul,mul_one,
      smul_tmul', smul_eq_mul, mul_one, cancelBaseChange_tmul, Algebra.smul_def, mul_one]

theorem quotientPoints_natural (hf : Function.Surjective f) (n : ℕ)
    (g : A →ₐ[R] B) (N : Grassmannian A (A ⊗[R] M) n) :
    (quotientPoints f hf n B (Grassmannian.map g N)).val =
      mapPlane g.toRingHom (quotientPoints f hf n A N).val := by
  let _ : Algebra A B := g.toAlgebra
  let _ : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' (IsScalarTower.algebraMap_eq R A B)
  symm
  apply grass_eq_of_le
  change Submodule.span B (mapAmbient (α:=α) (β:=β) (algebraMap A B) ''
    ((quotientPoints f hf n A N).val.toSubmodule : Set _)) ≤ _
  rw [quotientPoints_submodule,quotientPoints_submodule]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  change quotientFrame f B (mapAmbient (algebraMap A B) x) ∈
    (Grassmannian.baseChangeMkQ B N.toSubmodule).ker
  rw [quotientFrame_change,LinearMap.mem_ker,Grassmannian.baseChangeMkQ,LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul]
  have h : N.toSubmodule.mkQ (quotientFrame f A x) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hx
  rw [h,tmul_zero]

end Change
end Schubert.Atlas
