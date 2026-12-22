module

public import Schubert.WitnessCharts
public import Mathlib.Algebra.DualNumber

@[expose] public section

/-! # A vertical frame tangent gives two lifts of the same normalized inputs

The square-zero identity for the full framed projection is applied
before any change to normalized charts. No dimension argument enters
this construction.
-/

noncomputable section
namespace Schubert.Witness
open FrameMap GrassIncidence Descent TrivSqZeroExt DualNumber

universe u
variable {α β ι K : Type u} [Field K]

abbrev dual (K : Type u) [Field K] : K[ε] →ₐ[K] K := fstHom K K K

theorem dual_nil : IsNilpotent (RingHom.ker (dual K).toRingHom) := by
  refine ⟨2,?_⟩
  change (RingHom.ker (dual K).toRingHom)^2 = (0 : Ideal K[ε])
  rw [_root_.pow_two (RingHom.ker (dual K).toRingHom),Ideal.zero_eq_bot]
  apply bot_unique
  apply Ideal.mul_le.mpr
  intro x hx y hy
  apply Ideal.mem_bot.mpr
  change fst x = 0 at hx
  change fst y = 0 at hy
  apply TrivSqZeroExt.ext
  · rw [fst_mul,hx,zero_mul,fst_zero]
  · rw [DualNumber.snd_mul,hx,hy,zero_mul,mul_zero,add_zero,snd_zero]

theorem epsilon_inj (c : K) (h : (ε : K[ε]) * algebraMap K K[ε] c = 0) : c = 0 := by
  have eq := congrArg TrivSqZeroExt.snd h
  rw [DualNumber.snd_mul, fst_eps, snd_eps, zero_mul, zero_add, one_mul, snd_zero] at eq
  exact eq

variable [Fintype α] [Fintype β] {a : ι → ℕ}

abbrev constant (z : SFrame K α β a) : SFrame K[ε] α β a :=
  sourceMap (algebraMap K K[ε]) z

omit [Fintype α] in
theorem constant_entries (z : SFrame K α β a) :
    sEquiv (a := a) (constant z) = (fun j => algebraMap K K[ε] (entries z j)) := by
  funext j
  rcases j with ((⟨_,_⟩ | ⟨⟨_,_⟩,_⟩) | (⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩)) <;> rfl

omit [Fintype α] in
theorem tangent_nonzero (v : SFrame K α β a) (h : (ε : K[ε]) • constant v = 0) : v = 0 := by
  apply entries_injective (a := a)
  have eq := congrArg (sEquiv (a := a)) h
  rw [map_smul,constant_entries,map_zero] at eq
  rw [map_zero]
  exact funext fun j => epsilon_inj _ (congrFun eq j)

theorem lift_differential_zero (z v : SFrame K α β a) (h : differential z v = 0) :
    differential (constant z) (constant v) = 0 := by
  have eq := map_polynomial_diff (a := a) (algebraMap K K[ε]) (entries z) (entries v)
  change (fun j => algebraMap K K[ε] (tEquiv (a := a) (differential z v) j)) = _ at eq
  rw [h,map_zero,← constant_entries,← constant_entries, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply] at eq
  apply (tEquiv (a := a)).injective
  rw [map_zero,← eq]
  exact funext fun _ => map_zero _

def dualFrame (z v : SFrame K α β a) : SFrame K[ε] α β a := constant z + (ε : K[ε]) • constant v

theorem dualFrame_forget (z v : SFrame K α β a) (h : differential z v = 0) :
    forget (dualFrame z v) = targetMap (algebraMap K K[ε]) (forget z) := by
  rw [dualFrame,square_zero _ _ eps_pow_two,lift_differential_zero z v h,smul_zero,add_zero]
  exact forget_sourceMap _ _

omit [Fintype α] in
theorem dualFrame_reduce (z v : SFrame K α β a) :
    sourceMap (dual K).toRingHom (dualFrame z v) = z := by
  apply entries_injective (a:=a)
  rw [sEquiv_sourceMap,dualFrame,map_add,map_smul,constant_entries,constant_entries]
  funext j
  change dual K (algebraMap K K[ε] (entries z j) + ε * algebraMap K K[ε] (entries v j)) = _
  rw [map_add,map_mul,AlgHom.commutes,show dual K ε = 0 from rfl,zero_mul,add_zero]
  rfl

omit [Fintype α] in
theorem dualFrame_zero (z : SFrame K α β a) : dualFrame z 0 = constant z := by
  have zero : constant (0 : SFrame K α β a) = 0 := by
    apply (sEquiv (a:=a)).injective
    rw [constant_entries,map_zero,map_zero]
    exact funext fun _ => map_zero _
  rw [dualFrame,zero,smul_zero,add_zero]

theorem dual_injective {γ : ι → Type u} [∀ i, Fintype (γ i)]
    (s : Splittings K α β (fun i => Fintype.card β - a i) γ)
    (z : SFrame K α β a) (n : Normalized s (forget z))
    (inj : Function.Injective (output s z (dual K))) : Function.Injective (differential z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have good (u : SFrame K α β a) (hu : differential z u = 0) :
      Normalized (extendSplittings K[ε] s) (forget (dualFrame z u)) := by
    rw [dualFrame_forget z u hu]
    exact normalized_map s _ (compatible_extendSplittings K[ε] s) _ n
  let f := fun u h => (⟨dualFrame z u,dualFrame_reduce z u,good u h⟩ : BasedSource s z (dual K))
  have eq : f v hv = f 0 (map_zero _) :=
    inj (Subtype.ext ((dualFrame_forget z v hv).trans (dualFrame_forget z 0 (map_zero _)).symm))
  have h : dualFrame z v = dualFrame z 0 := congrArg Subtype.val eq
  rw [dualFrame_zero,dualFrame,add_eq_left] at h
  exact tangent_nonzero _ h

end Schubert.Witness
