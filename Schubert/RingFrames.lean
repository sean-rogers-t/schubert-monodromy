module

public import Schubert.TestPoint
public import Schubert.LocalDescent
public import Schubert.ChartEquations

@[expose] public section

/-! # Reading based local ring maps as normalized frames

Both bijections use the inverse to localization on test points and the
equivalence between the original slice equations and normalization.
-/

noncomputable section
namespace Schubert.Descent
open Jet FrameMap GrassIncidence MvPolynomial

variable {K R α β ι : Type*} [Field K] [CommRing R] [Algebra K R] [Fintype α] [Fintype β]
  [Fintype ι] {γ : ι → Type*} {a : ι → ℕ} [∀ i, Fintype (γ i)]
  (s : Splittings K α β (fun i => Fintype.card β - a i) γ) (z : SFrame K α β a)
  [DecidableEq (TgtIdx α β a)] (ρ : R →ₐ[K] K)

omit [Fintype α] [Fintype ι] [DecidableEq (TgtIdx α β a)] in
theorem sEquiv_sourceMap (w : SFrame R α β a) :
    entries (sourceMap ρ.toRingHom w) = fun j => ρ (sEquiv (a:=a) w j) := by
  funext j
  rcases j with ((⟨_,_⟩ | ⟨⟨_,_⟩,_⟩) | (⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩)) <;> rfl

abbrev BasedSource :=
  {w : SFrame R α β a // sourceMap ρ.toRingHom w = z ∧
    Normalized (extendSplittings R s) (forget w)}

abbrev BasedTarget :=
  {F : Target R α β (fun i => Fintype.card β - a i) //
    targetMap ρ.toRingHom F = forget z ∧ Normalized (extendSplittings R s) F}

variable (n : Normalized s (forget z)) (hρ : ∀ r, ρ r ≠ 0 → IsUnit r)

def readSource (n : Normalized s (forget z)) (p : TestPoint (sourceI_le s z) ρ) :
    BasedSource s z ρ := by
  refine ⟨(sEquiv (a:=a)).symm (Jet.read _ _ p),?_,?_⟩
  · apply entries_injective
    rw [sEquiv_sourceMap,LinearEquiv.apply_symm_apply]
    exact funext p.property.2
  · rw [← sourceI_iff s _ (compatible_extendSplittings R s) z n,
      LinearEquiv.apply_symm_apply]
    exact read_zero _ _ p

def readTarget (n : Normalized s (forget z)) (p : TestPoint (targetI_le s z) ρ) :
    BasedTarget s z ρ := by
  refine ⟨(tEquiv (a:=a)).symm (Jet.read _ _ p),?_,?_⟩
  · apply (tEquiv (a:=a)).injective
    rw [tEquiv_targetMap,LinearEquiv.apply_symm_apply]
    exact funext p.property.2
  · rw [← targetI_iff s _ (compatible_extendSplittings R s) z n,
      LinearEquiv.apply_symm_apply]
    exact read_zero _ _ p

include n hρ

theorem readSource_bijective : Function.Bijective (readSource s z ρ n) := by
  constructor
  · intro p q e
    exact read_injective _ _ ((sEquiv (a:=a)).symm.injective (congrArg Subtype.val e))
  · rintro ⟨w,red,norm⟩
    have eq := sEquiv_sourceMap ρ w
    rw [red] at eq
    obtain ⟨p,hp⟩ := read_exists (sourceI_le s z) ρ hρ (sEquiv (a:=a) w)
      (congrFun eq.symm) ((sourceI_iff s _ (compatible_extendSplittings R s) z n w).mpr norm)
    refine ⟨p,Subtype.ext ?_⟩
    change (sEquiv (a:=a)).symm (Jet.read _ _ p) = w
    rw [hp,LinearEquiv.symm_apply_apply]

theorem readTarget_bijective : Function.Bijective (readTarget s z ρ n) := by
  constructor
  · intro p q e
    exact read_injective _ _ ((tEquiv (a:=a)).symm.injective (congrArg Subtype.val e))
  · rintro ⟨F,red,norm⟩
    have eq := tEquiv_targetMap (a:=a) ρ.toRingHom F
    rw [red] at eq
    obtain ⟨p,hp⟩ := read_exists (targetI_le s z) ρ hρ (tEquiv (a:=a) F)
      (congrFun eq.symm) ((targetI_iff s _ (compatible_extendSplittings R s) z n F).mpr norm)
    refine ⟨p,Subtype.ext ?_⟩
    change (tEquiv (a:=a)).symm (Jet.read _ _ p) = F
    rw [hp,LinearEquiv.symm_apply_apply]

end Schubert.Descent
