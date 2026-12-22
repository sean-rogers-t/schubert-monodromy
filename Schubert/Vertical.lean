module

public import Schubert.GrassIncidence
public import Schubert.IntrinsicGraph
public import Schubert.UniversalFrame

@[expose] public section

/-!
# The frame directions and the equations fixing them

In a chart where p F = 1, the retraction on target velocities sends
Y to F p Y. Its image consists of changes of input bases, and its
kernel is the normalized Grassmannian coordinate space.
-/

noncomputable section
namespace Schubert.Descent
open FrameMap GrassGraph GrassIncidence

variable {R α β ι : Type*} [CommRing R] {d : ι → ℕ} {γ : ι → Type*}

theorem frameLin_injective :
    Function.Injective (frameLin (R := R) (α := α) (β := β) (d := d)) :=
  Function.LeftInverse.injective (g := pack) pack_frameLin

theorem lin_add (Y Z : Target R α β d) (i : ι) :
    frameLin (Y + Z) i = frameLin Y i + frameLin Z i := by
  apply LinearMap.ext
  rintro ⟨c,t⟩
  simp only [LinearMap.add_apply,frameLin_apply,Prod.fst_add,Prod.snd_add,Pi.add_apply,
    smul_add,Matrix.add_mulVec]
  exact Prod.ext (add_add_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)

theorem lin_smul (c : R) (Y : Target R α β d) (i : ι) :
    frameLin (c • Y) i = c • frameLin Y i := by
  apply LinearMap.ext
  rintro ⟨t,x⟩
  simp only [LinearMap.smul_apply,frameLin_apply,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,
    smul_add,Matrix.smul_mulVec, Prod.smul_mk,smul_comm t c]

variable (s : Splittings R α β d γ) (F : Target R α β d)

def vertical : Target R α β d →ₗ[R] Target R α β d where
  toFun Y := pack fun i => (frameLin F i).comp ((proj (s i)).comp (frameLin Y i))
  map_add' Y Z := by
    apply frameLin_injective
    funext i
    rw [lin_add, frameLin_pack,frameLin_pack,frameLin_pack,lin_add,
      LinearMap.comp_add, LinearMap.comp_add]
  map_smul' c Y := by
    apply frameLin_injective
    funext i
    rw [RingHom.id_apply,lin_smul,frameLin_pack,frameLin_pack,lin_smul,
      LinearMap.comp_smul,LinearMap.comp_smul]

theorem vertical_apply (Y : Target R α β d) (i : ι) (c) :
    frameLin (vertical s F Y) i c = frameLin F i (proj (s i) (frameLin Y i c)) := by
  simp only [vertical,LinearMap.coe_mk,AddHom.coe_mk,frameLin_pack,LinearMap.comp_apply]

theorem vertical_eq (n : Normalized s F) (Y : Target R α β d) :
    vertical s F Y = F ↔ Normalized s Y := by
  have fixed (i : ι) (c) : proj (s i) (frameLin F i c) = c := DFunLike.congr_fun (n i) c
  constructor
  · intro h i
    apply LinearMap.ext
    intro c
    have he := vertical_apply s F Y i c
    rw [h] at he
    exact (Function.LeftInverse.injective (show Function.LeftInverse (proj (s i))
      (frameLin F i) from fixed i) he).symm
  · intro h
    apply frameLin_injective
    funext i
    apply LinearMap.ext
    intro c
    rw [vertical_apply,show proj (s i) (frameLin Y i c) = c from DFunLike.congr_fun (h i) c]

theorem idempotent (n : Normalized s F) (Y : Target R α β d) :
    vertical s F (vertical s F Y) = vertical s F Y := by
  apply frameLin_injective
  funext i
  apply LinearMap.ext
  intro c
  rw [vertical_apply, vertical_apply]
  exact congrArg (frameLin F i) (DFunLike.congr_fun (n i) _)

variable [Fintype β] {a : ι → ℕ}

def P (s : Splittings R α β (fun i => Fintype.card β - a i) γ)
    (F : Target R α β (fun i => Fintype.card β - a i)) :
    (TgtIdx α β a → R) →ₗ[R] (TgtIdx α β a → R) :=
  (tEquiv (a := a)).toLinearMap.comp ((vertical s F).comp (tEquiv (a := a)).symm.toLinearMap)

theorem P_apply (s : Splittings R α β (fun i => Fintype.card β - a i) γ)
    (F Y : Target R α β (fun i => Fintype.card β - a i)) :
    P (a := a) s F (tEquiv (a := a) Y) = tEquiv (a := a) (vertical s F Y) := by
  simp only [P,LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]

theorem P_zero_iff (s : Splittings R α β (fun i => Fintype.card β - a i) γ)
    (F Y : Target R α β (fun i => Fintype.card β - a i)) (n : Normalized s F) :
    P (a := a) s F (tEquiv (a := a) Y - tEquiv (a := a) F) = 0 ↔ Normalized s Y := by
  rw [map_sub,P_apply,P_apply,(vertical_eq s F n F).mpr n,sub_eq_zero,
    (tEquiv (a:=a) (R:=R) (α:=α) (β:=β)).injective.eq_iff,vertical_eq s F n]

variable {K : Type*} [Field K] [Fintype α]

omit [Fintype β] in
theorem lifts (s : Splittings K α β d γ) (z : Source K α β d) (Y : Target K α β d) :
    vertical s (forget z) Y ∈ LinearMap.range (differential z) := by
  apply Intrinsic.allowed_le z
  refine ⟨0,fun i c _ => ?_⟩
  rw [LinearMap.zero_apply,sub_zero]
  exact (le_sup_right : Intrinsic.planes (forget z) i ≤ Intrinsic.graph z ⊔ _)
    ⟨_,(vertical_apply s (forget z) Y i c).symm⟩

end Schubert.Descent
