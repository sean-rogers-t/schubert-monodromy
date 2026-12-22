module

public import Schubert.PenNear
public import Schubert.PenTransfer
public import Schubert.PenTopo
public import Schubert.PenFamily
public import Schubert.PenAvoidGood
public import Schubert.TopologicalMonodromy

@[expose] public section

/-! # Maps from the family to the true transverse locus

An independent framed input has a continuous presentation as a point
of a good pencil, with the parameter fixed at the negative offset.
Forgetting the velocity and the frame has exactly the original value.
-/

noncomputable section
namespace Schubert.PenPresent
open FrameInputs hiding shift
open Analytic FrameMap Intrinsic PenFamily PenNormal PenTopo MvPolynomial
open scoped Classical

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    {J : Type}

theorem continuous_shift (e : J → Prop) [DecidablePred e] (v : J → ℚ) (c : ℚ) :
    Continuous (shift (K:=ℂ) e v c) := by
  refine continuous_pi fun j => ?_
  cases j with
  | inl j => exact (continuous_apply j).add continuous_const
  | inr j => exact continuous_const

theorem recover (e : J → Prop) [DecidablePred e] (v : J → ℚ) (c : ℚ) (x : J → ℂ) :
    y e (shift e v c x) (-(algebraMap ℚ ℂ c)) = x := by
  funext j
  by_cases h : e j <;> simp [y,PenAvoid.affine,shift,dir,h]

def Valid (p : MvPolynomial (TgtIdx α β a) ℚ) : Prop :=
  ∀ x : TgtIdx α β a → ℂ, aeval x p ≠ 0 →
    let F := (tEquiv (a:=a)).symm x
    ∃ h : ∀ i, Function.Injective (frame F i), Transverse (a:=a) (inputPoints F h)

variable (e : TgtIdx α β a → Prop) [DecidablePred e]
    {p : MvPolynomial (TgtIdx α β a) ℚ} {R : MvPolynomial (TgtIdx α β a ⊕ TgtIdx α β a) ℚ}

def framePoint (R : MvPolynomial (TgtIdx α β a ⊕ TgtIdx α β a) ℚ) (ok : Valid p) :
    C(Total (G e p R), Good α β a) where
  toFun q := ⟨(tEquiv (a:=a)).symm (y e q.val.1.val q.val.2),ok _ q.property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (tEquiv (R:=ℂ) (α:=α) (β:=β) (a:=a)).symm.toContinuousLinearEquiv.continuous.comp
      ((continuous_y e).comp
        (continuous_subtypeVal.fst.subtypeVal.prodMk continuous_subtypeVal.snd))

def actual (R : MvPolynomial (TgtIdx α β a ⊕ TgtIdx α β a) ℚ) (ok : Valid p) :
    C(Total (G e p R), Locus α β a) :=
  (⟨present,continuous_present⟩ : C(Good α β a,Locus α β a)).comp (framePoint e R ok)

variable {v : TgtIdx α β a → ℚ} {c : ℚ} {y₀ : TargetSpace α β a}

def place (np : p ≠ 0) (hv : aeval (shift e v c (tEquiv (a:=a) y₀)) R ≠ 0) :
    C(Base ℂ α β a,Total (G e p R)) where
  toFun b :=
    ⟨(⟨shift e v c (tEquiv (a:=a) b.val),every_independent e v c hv b.property⟩,
      -(algebraMap ℚ ℂ c)),by
        change aeval (y e (shift e v c (tEquiv (a:=a) b.val)) _) p ≠ 0
        rw [recover]
        exact fun h => np (algebraicIndependent_iff.mp b.property _ h)⟩
  continuous_toFun := by
    have ht := (tEquiv (R:=ℂ) (α:=α) (β:=β) (a:=a)).toContinuousLinearEquiv.continuous
    exact ((((continuous_shift e v c).comp (ht.comp continuous_subtypeVal)).subtype_mk _).prodMk
      continuous_const).subtype_mk _

theorem compatible (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (ok : Valid p) (np : p ≠ 0) (hv : aeval (shift e v c (tEquiv (a:=a) y₀)) R ≠ 0) :
    (actual e R ok).comp (place e np hv) =
      (⟨toLocus hk hm cap total,continuous_toLocus hk hm cap total⟩ :
        C(Base ℂ α β a,Locus α β a)) := by
  apply ContinuousMap.ext
  intro b
  apply congrArg present
  apply Subtype.ext
  change (tEquiv (a:=a)).symm
    (y e (shift e v c (tEquiv (a:=a) b.val)) (-(algebraMap ℚ ℂ c))) = b.val
  rw [recover,LinearEquiv.symm_apply_apply]

end Schubert.PenPresent
