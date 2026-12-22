module

public import Schubert.BHolData
public import Schubert.BGenSurface

@[expose] public section

/-! # Comparing affine parameters on a geometric pencil -/

noncomputable section
namespace Schubert.BHol
open Set Filter Topology Module Intrinsic PenFlag PenMember FrameInputs OneInput BGen Global FrameMap
open scoped Classical OnePoint

def frac (p q : ℂ) : OnePoint ℂ := if q = 0 then ∞ else ↑(p/q)

variable {α β ι : Type} [Fintype α] [Fintype β] {a : ι → ℕ} {i : ι}
    {P : Flag ℂ α β a i} {d : ℕ}

structure Line (P : Flag ℂ α β a i) where
  l : OnePoint ℂ ≃ₜ Base P
  p : V α β →ₗ[ℂ] ℂ
  q : V α β →ₗ[ℂ] ℂ
  ker : ∀ w ∈ P.hi, w ∈ P.lo ↔ p w = 0 ∧ q w = 0
  read : ∀ z : Base P, ∀ w ∈ underlying z.val i, w ∉ P.lo →
    l.symm z = frac (p w) (q w)

theorem frame_line [DecidablePred (slots α β a i)] (x v : TgtIdx α β a → ℂ) (h : Adapted i x v) :
    ∃ L : Line (flagOf i x v h), (L.l ∞).val = member i x v h none := by
  let P := flagOf i x v h
  let l := PenParam.homeomorph i x v h
  obtain ⟨p,q,e,ker⟩ := BDet.leading_forms (extended x v i) h.1
  refine ⟨⟨l,p,q,ker,?_⟩,rfl⟩
  intro z
  obtain ⟨t,rfl⟩ := l.surjective z
  rw [l.symm_apply_apply]
  intro w hw nw
  change w ∈ LinearMap.range (frame (family i x v t) i) at hw
  obtain ⟨⟨r,u⟩,rfl⟩ := hw
  have ht := family_apply i x v (show Option ℂ from t) r u
  rw [ht] at nw ⊢
  induction t using OnePoint.rec with
  | infty => exact (show (∞ : OnePoint ℂ) = frac (p (extended x v i (r,0,u))) (q (extended x v i (r,0,u))) by rw [(e _ _ _).2,frac,ite_eq_left rfl])
  | coe t =>
    have ne : r ≠ 0 := by
      intro hr
      apply nw
      exact (ker _ (LinearMap.mem_range_self _ _)).mpr (by simp [coord,e,hr])
    change (↑t : OnePoint ℂ) =
      frac (p (extended x v i (r*t,r,u))) (q (extended x v i (r*t,r,u)))
    rw [(e _ _ _).1,(e _ _ _).2,frac,ite_eq_right ne,mul_div_cancel_left₀ _ ne]

private theorem shift_leading {α β ι : Type} [Fintype α] [Fintype β] {a : ι → ℕ} {i : ι}
    [DecidablePred (slots α β a i)] (x v : TgtIdx α β a → ℂ) (h : Adapted i x v) (b : ℂ) :
    ∃ (y w : TgtIdx α β a → ℂ) (k : Adapted i y w),
      flagOf i y w k = flagOf i x v h ∧
      member i y w k none = member i x v h (some b) := by
  let W := Fin (Fintype.card β - a i) → ℂ
  let E : (ℂ × ℂ × W) ≃ₗ[ℂ] (ℂ × ℂ × W) :=
    { toFun := fun z => (z.2.1+z.1*b,z.1,z.2.2)
      invFun := fun z => (z.2.1,z.1-z.2.1*b,z.2.2)
      left_inv := by intro z; simp
      right_inv := by intro z; simp
      map_add' := by intros; simp [add_mul]; ring
      map_smul' := by intros; simp [mul_add,mul_assoc] }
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
    apply congrArg LinearMap.range
    apply LinearMap.ext
    intro u
    change extended x v i (0+0*b,0,u) = extended x v i (0,0,u)
    simp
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
    change frame (family i y w none) j = frame (family i x v (some b)) j
    by_cases hj : j = i
    · subst j
      apply LinearMap.ext
      rintro ⟨c,u⟩
      rw [family_apply,family_apply,hy]
      change extended x v i (0+c*b,c,u) = extended x v i (c*b,c,u)
      rw [zero_add]
    · rw [family_fixed i y w none j hj,family_fixed i x v (some b) j hj,family_zero,family_zero]
      exact hw ⟨j,hj⟩


theorem line_at [Fintype ι] (P : Flag ℂ α β a i) (B : Base P) :
    ∃ L : Line P, L.l ∞ = B := by
  obtain ⟨x,v,h,b,rfl,hb⟩ := recenter P B
  obtain ⟨y,w,k,eq,he⟩ := shift_leading x v h b
  have u : ∃ L : Line (flagOf i x v h), (L.l ∞).val = member i y w k none := by
    rw [← eq]
    exact frame_line y w k
  obtain ⟨L,hL⟩ := u
  exact ⟨L,Subtype.ext (hL.trans (he.trans hb))⟩

theorem fractional (L : Line P) (g : ℂ → Base P) (h : AffineParam g) :
    ∃ A B C D : ℂ, B*C-A*D ≠ 0 ∧ ∀ t : ℂ, L.l.symm (g t) = frac (A+t*B) (C+t*D) := by
  obtain ⟨inst,x,v,u,b,eq,par⟩ := h
  let := inst
  let M := extended x v i
  have hi : LinearMap.range M = P.hi := congrArg Flag.hi eq
  have lo : LinearMap.range (tail M) = P.lo := congrArg Flag.lo eq
  have ker : ∀ w ∈ LinearMap.range M, w ∈ LinearMap.range (tail M) ↔
      L.p w = 0 ∧ L.q w = 0 := by rw [hi,lo]; exact L.ker
  obtain ⟨c,p,q,nc,coords,_,det⟩ := BDet.wedge_in_frame M u.1 L.p L.q ker
  let U := M (b,1,0)
  let T := M (1,0,0)
  refine ⟨L.p U,L.p T,L.q U,L.q T,?_,?_⟩
  · have hh := det U (LinearMap.mem_range_self _ _) T (LinearMap.mem_range_self _ _)
    rw [BDet.wedge_apply,show q U = 1 from (coords b 1 0).2,
      show p T = 1 from (coords 1 0 0).1,show q T = 0 from (coords 1 0 0).2,
      one_mul,mul_zero,sub_zero,mul_one,mul_comm (L.q U)] at hh
    exact hh.symm ▸ nc
  intro t
  have add : M (b+t,1,0) = U + t • T := by
    unfold U T
    rw [← map_smul,← map_add]
    simp
  have mem : M (b+t,1,0) ∈ underlying (g t).val i := by
    rw [par]
    refine ⟨(1,0),?_⟩
    rw [family_apply,coord,one_mul]
  have nw : M (b+t,1,0) ∉ P.lo := by
    rw [← lo]
    rintro ⟨w,he⟩
    have hw : ((0:ℂ),(0:ℂ),w) = (b+t,1,0) := u.1 he
    exact zero_ne_one (congrArg (fun e => e.2.1) hw)
  rw [L.read (g t) _ mem nw,add,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

end Schubert.BHol
