module

public import Schubert.AnalyticSwap
public import Schubert.PenFlagBasic

@[expose] public section

/-! # Every input supplies a normal direction

The affine parameter is allowed to change the *first* column only.
Full support of the left relation on the marked incidence differential
guarantees a transverse coordinate even under this restriction.
-/

noncomputable section
namespace Schubert.PenNormal
open FrameMap Matrix Augmented Jet MvPolynomial PenFlag
open scoped Classical

variable {K J : Type} [Field K] [CharZero K]

def dir (K : Type) [Field K] [CharZero K] (e : J → Prop) [DecidablePred e]
    (v : J → ℚ) : J → K := fun j => if e j then algebraMap ℚ K (v j) else 0

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    {sq : (ι × β) ≃ Out α β ι a} {z : SFrame K α β a}

def tangent (z : SFrame K α β a) : Submodule K (TgtIdx α β a → K) :=
  LinearMap.range ((tEquiv (a:=a)).toLinearMap.comp (differential z))

theorem normal (h : Survives ℚ sq z) (i : ι) [DecidablePred (slots α β a i)] :
    ∃ v : TgtIdx α β a → ℚ, dir K (slots α β a i) v ∉ tangent z := by
  obtain ⟨_,_,_,_,y,_,live,hl⟩ := h.local_data
  obtain ⟨r,hyr⟩ := Function.ne_iff.mp (live i)
  change y (i,r) ≠ 0 at hyr
  let b := fun l s => (Pi.single (i,r) (1 : K) : ι × β → K) (l,s)
  let Y : Target K α β (fun l => Fintype.card β - a l) := (b,0)
  let v : TgtIdx α β a → ℚ := Pi.single (.inl (i,r)) 1
  have eq : dir K (slots α β a i) v = tEquiv (a:=a) Y := by
    funext j
    by_cases hj : j = .inl (i,r)
    · subst j
      change (if slots α β a i (.inl (i,r)) then algebraMap ℚ K (v (.inl (i,r))) else 0) =
        b i r
      simp [slots,v,b]
    rw [dir,show v j = 0 from Pi.single_eq_of_ne hj _,map_zero,ite_self]
    rcases j with (⟨l,s⟩ | ⟨l,s⟩ | ⟨l,s,t⟩ | ⟨l,s,t⟩)
    · change 0 = (Pi.single (i,r) (1 : K) : ι × β → K) (l,s)
      symm
      apply Pi.single_eq_of_ne
      exact (id  (show (l,s) ≠ (i,r) from fun e => hj (congrArg Sum.inl e)))
    all_goals rfl
  refine ⟨v,?_⟩
  rw [eq]
  rintro ⟨dz,hd⟩
  have ed : differential z dz = Y := (tEquiv (a:=a)).injective hd
  have block := differential_block sq z (sourceChange sq z dz)
  rw [LinearEquiv.symm_apply_apply, ← differential_apply, ed] at block
  have hz : y ⬝ᵥ (targetChange z Y).1 = 0 := by
    rw [block, dotProduct_mulVec, hl,zero_dotProduct]
  have fst : (targetChange z Y).1 = Pi.single (i,r) (1 : K) := by
    funext j
    change (b j.1 - z.1.1 *ᵥ (0 : α → K) - ((0 : Matrix β (Fin (Fintype.card β - a j.1)) K) - z.1.1 * (0 : Matrix α (Fin (Fintype.card β - a j.1)) K)) *ᵥ z.1.2 j.1) j.2 = _
    simp only [Matrix.mul_zero, sub_zero, mulVec_zero, zero_mulVec]
    rfl
  rw [fst,dotProduct_single,mul_one] at hz
  exact hyr hz

theorem independent (h : Survives ℚ sq z) {u : TgtIdx α β a → K}
    (hu : u ∉ tangent z) [Algebra K ℂ] [IsScalarTower ℚ K ℂ]
    {t : ℂ} (ht : Transcendental K t) :
    AlgebraicIndependent ℚ ((algebraMap K ℂ ∘ values z) + t • (algebraMap K ℂ ∘ u)) := by
  obtain ⟨b,hb⟩ := h.branch.equation
  refine FrameArc.independent h.branch b ((hb b).mpr (dvd_refl _)) ?_ ht
  intro bad
  obtain ⟨D,hD⟩ := extend_velocity _ _ h.branch b hb bad
  apply hu
  refine ⟨differentiate D z,?_⟩
  change tEquiv (a:=a) (differential z (differentiate D z)) = u
  rw [differentiate_forget,target_diff]
  exact funext hD

end Schubert.PenNormal
