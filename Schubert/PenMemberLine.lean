module

public import Schubert.PenMemberBasic

@[expose] public section

/-!
# Interpolation between members of a pencil

Linear interpolation takes place in the frame coordinates. The tail
stays fixed and the moving columns stay inside the larger flag member,
including when the endpoint is the direction at infinity.
-/

noncomputable section
namespace Schubert.PenMember
open PenFlag Global FrameMap Intrinsic Analytic FrameInputs Pair Module

variable {α β ι : Type} [Fintype α] [Fintype β] {a : ι → ℕ}

omit [Fintype α] in
private theorem frame_between (x : TgtIdx α β a → ℂ)
    (Y : TargetSpace α β a) (s : ℂ) (j : ι) (c) :
    frame ((tEquiv (a:=a)).symm (interpolate x (tEquiv (a:=a) Y) s)) j c =
      frame ((tEquiv (a:=a)).symm x) j c + s •
        (frame Y j c - frame ((tEquiv (a:=a)).symm x) j c) := by
  have eq : interpolate x (tEquiv (a:=a) Y) s = x + s • (tEquiv (a:=a) Y - x) := rfl
  rw [eq,map_add,map_smul,map_sub,LinearEquiv.symm_apply_apply,frame_add,frame_smul,
    ← frameEquiv_apply (Y - _),map_sub]
  rfl

variable (i : ι) [DecidablePred (slots α β a i)] (x v : TgtIdx α β a → ℂ)
    (h : Adapted i x v)

theorem interpolate_belongs (t : Option ℂ) (s : ℂ)
    (inj : ∀ j, Function.Injective (frame ((tEquiv (a:=a)).symm
      (interpolate x (tEquiv (a:=a) (family i x v t)) s)) j)) :
    Belongs (flagOf i x v h) (inputPoints _ inj) := by
  let P := flagOf i x v h
  let Z := family i x v (some 0)
  let Y := family i x v t
  let W := (tEquiv (a:=a)).symm (interpolate x (tEquiv (a:=a) Y) s)
  have between (j) (c) : frame W j c = frame Z j c + s • (frame Y j c - frame Z j c) := by
    unfold Z
    rw [family_zero]
    exact frame_between x Y s j c
  have top (r) (c) : frame (family i x v r) i c ∈ P.hi :=
    (member_belongs i x v h r).2.1.le (LinearMap.mem_range_self _ _)
  have tail_eq (r) (w) : frame (family i x v r) i (0,w) = tail (extended x v i) w := by
    rw [family_apply,tail_apply]
    cases r <;> simp [PenFlag.coord]
  have lower : P.lo ≤ planes W i := by
    rintro _ ⟨w,rfl⟩
    refine ⟨(0,w),?_⟩
    rw [between]
    unfold Y Z
    rw [tail_eq,tail_eq,sub_self,smul_zero,add_zero]
  have upper : planes W i ≤ P.hi := by
    rintro _ ⟨c,rfl⟩
    rw [between]
    exact P.hi.add_mem (top _ c) (P.hi.smul_mem s (P.hi.sub_mem (top _ c) (top _ c)))
  have dim : finrank ℂ (planes W i) = 1 + (Fintype.card β - a i) := by
    rw [planes,LinearMap.finrank_range_of_inj (inj i),finrank_prod,finrank_self,finrank_pi,
      Fintype.card_fin]
  refine ⟨lt_of_le_of_ne lower ?_,lt_of_le_of_ne upper ?_,?_⟩
  · intro eq
    change P.lo = planes W i at eq
    rw [← eq,P.dim_lo] at dim
    omega
  · intro eq
    change planes W i = P.hi at eq
    rw [eq,P.dim_hi] at dim
    omega
  · intro j
    have eq : frame W j.val = frame Z j.val := by
      apply LinearMap.ext
      intro c
      rw [between]
      unfold Y Z
      rw [family_fixed i x v t j.val j.property,sub_self,smul_zero,add_zero]
    change LinearMap.range (frame W j.val) = _
    rw [eq]
    exact flagOf_fixed i x v h (some 0) j

end Schubert.PenMember
