module

public import Schubert.BDetBasic
public import Schubert.IntrinsicVelocity

@[expose] public section

/-! # Ambient regularity supplies all rows except the pencil derivative

An ambient endomorphism realizes the desired displacement of each
nonzero mark. The regularity criterion then absorbs the remaining
discrepancy into the solution and input spaces. A multiple of each
mark sets the normalization independently.
-/

noncomputable section
namespace Schubert.BDet
open Intrinsic

abbrev R₀ (ι F : Type) := (ι → F) × (ι → ℂ)

variable {E F V ι : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup V] [Module ℂ V] (W : ι → Submodule ℂ V) (v : ι → E) (m : ∀ j, W j)
    (Q : V →ₗ[ℂ] F) (l : ∀ j, W j →ₗ[ℂ] ℂ)

def T₀ : D E F W →ₗ[ℂ] R₀ ι F where
  toFun x := (fun j => x.1 (v j) - Q (x.2 j), fun j => l j (x.2 j))
  map_add' x y := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => map_add (l j) _ _)
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, LinearMap.add_apply,
      Submodule.coe_add, map_add, add_sub_add_comm]
  map_smul' r x := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => map_smul (l j) r _)
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, LinearMap.smul_apply,
      Submodule.coe_smul_of_tower, map_smul, RingHom.id_apply, smul_sub]

theorem T₀_apply (x : D E F W) : T₀ W v Q l x =
    (fun j => x.1 (v j) - Q (x.2 j), fun j => l j (x.2 j)) := rfl

theorem surjective_T₀ (H : Submodule ℂ V) (G : E →ₗ[ℂ] V)
    (hv : ∀ j, G (v j) = m j) (hm : ∀ j, (m j : V) ∈ H)
    (hl : ∀ j, l j (m j) = 1) (hk : LinearMap.ker Q = H) (hQ : Function.Surjective Q)
    (reg : Regular H W) : Function.Surjective (T₀ W v Q l) := by
  rintro ⟨y,z⟩
  choose u hu using fun j => hQ (y j)
  choose p hp using fun j => (l j).exists_extend
  let Y := fun j => (p j).smulRight (u j)
  have hy (j) : Y j (m j) = u j := by
    have pl : p j (m j) = l j (m j) := DFunLike.congr_fun (hp j) (m j)
    rw [show Y j = _ from rfl, LinearMap.smulRight_apply, pl, hl, one_smul]
  obtain ⟨A,hA⟩ := (regular_iff_ambient _ _).mp reg Y
  have hQH (x : V) (hx : x ∈ H) : Q x = 0 :=
    LinearMap.mem_ker.mp (hk.symm ▸ hx)
  have h (j) : ∃ w : W j, Q (A (m j)) + Q w = y j := by
    obtain ⟨x,hx,w,hw,he⟩ := Submodule.mem_sup.mp (hA j (m j) (hm j) (m j).property)
    have eq := congrArg Q he
    rw [map_add, hQH x hx, zero_add, map_sub, hy, hu] at eq
    exact ⟨⟨w,hw⟩,by rw [show Q (⟨w,hw⟩ : W j) = _ from eq, add_sub_cancel]⟩
  choose w hw using h
  let c := fun j => (z j + l j (w j)) • m j - w j
  refine ⟨(Q.comp (A.comp G),c),Prod.ext (funext fun j => ?_) (funext fun j => ?_)⟩
  · change Q (A (G (v j))) - Q ↑(c j) = y j
    rw [hv, show c j = _ from rfl, Submodule.coe_sub, Submodule.coe_smul_of_tower,
      map_sub, map_smul, hQH (m j) (hm j), smul_zero, zero_sub, sub_neg_eq_add, hw]
  · change l j (c j) = z j
    rw [show c j = _ from rfl, map_sub, map_smul, hl, smul_eq_mul, mul_one, add_sub_cancel_right]

end Schubert.BDet
