module

public import Schubert.PenGraph

@[expose] public section

/-! # An affine coordinate around any chosen pencil member

Exchanging the two leading columns of the extended frame puts the
member at infinity at zero. The lower and upper bounds and every
fixed input stay unchanged. -/

noncomputable section
namespace Schubert.OneInput

open PenFlag PenMember FrameMap FrameInputs Intrinsic

private theorem swap_leading {α β ι : Type} [Fintype α] [Fintype β] {a : ι → ℕ} {i : ι}
    [DecidablePred (slots α β a i)] (x v : TgtIdx α β a → ℂ) (h : Adapted i x v) :
    ∃ (y w : TgtIdx α β a → ℂ) (k : Adapted i y w),
      flagOf i y w k = flagOf i x v h ∧
      member i y w k (some 0) = member i x v h none := by
  let W := Fin (Fintype.card β - a i) → ℂ
  let E : (ℂ × ℂ × W) ≃ₗ[ℂ] (ℂ × ℂ × W) :=
    { toFun := fun z => (z.2.1,z.1,z.2.2)
      invFun := fun z => (z.2.1,z.1,z.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let N := (extended x v i).comp E.toLinearMap
  let M := fun j : {j // j ≠ i} => frame ((tEquiv (a:=a)).symm x) j.val
  obtain ⟨p,hp⟩ := read_surjective (a:=a) i (N,M)
  let y := p ∘ Sum.inl
  let w := p ∘ Sum.inr
  have hy : extended y w i = N := congrArg Prod.fst hp
  have hw (j : {j // j ≠ i}) : frame ((tEquiv (a:=a)).symm y) j.val = M j :=
    congrFun (congrArg Prod.snd hp) j
  have k : Adapted i y w := by
    constructor
    · rw [hy]
      exact h.1.comp E.injective
    · intro j hj
      rw [hw ⟨j,hj⟩]
      exact h.2 _ hj
  refine ⟨y,w,k,PenFlag.Flag.ext ?_ ?_ ?_,?_⟩
  · change LinearMap.range (tail (extended y w i)) = _
    rw [hy]
    rfl
  · change LinearMap.range (extended y w i) = _
    rw [hy]
    unfold N
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr E.surjective)]
    rfl
  · funext j
    exact congrArg LinearMap.range (hw j)
  · funext j
    apply Module.Grassmannian.ext
    apply congrArg LinearMap.range
    change frame (family i y w (some 0)) j = frame (family i x v none) j
    by_cases hj : j = i
    · subst j
      apply LinearMap.ext
      rintro ⟨c,u⟩
      rw [family_apply,family_apply,hy]
      simp only [PenFlag.coord,mul_zero]
      rfl
    · rw [family_fixed i x v none j hj,family_zero,family_zero]
      exact hw ⟨j,hj⟩

/-- Every member of the complete pencil lies in an affine parameter chart
of adapted frames for the same flag. -/
theorem recenter {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    {i : ι} [DecidablePred (slots α β a i)] (P : Flag ℂ α β a i) (B : Base P) :
    ∃ (x v : TgtIdx α β a → ℂ) (h : Adapted i x v) (b : ℂ),
      ∃ _e : flagOf i x v h = P, (param i x v h b).val = B.val := by
  obtain ⟨x,v,h,rfl⟩ := flagOf_surjective P
  obtain ⟨t,ht⟩ := ((member_bij i x v h).2 _).mp B.property
  cases t with
  | some b => exact ⟨x,v,h,b,rfl,ht⟩
  | none =>
    obtain ⟨y,w,k,eq,hk⟩ := swap_leading x v h
    exact ⟨y,w,k,0,eq,hk.trans ht⟩

end Schubert.OneInput
