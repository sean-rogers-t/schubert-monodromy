module

public import Schubert.BCutAvoid

@[expose] public section

/-! # Line intersections on the relaxed tuple

Every solution of the relaxed problem belongs to a pencil member. If two
members have no common solution, the solution avoids the lower bound and
meets the upper bound in exactly one line.
-/

noncomputable section
namespace Schubert.BCut
open PenFlag PenMember OneInput Intrinsic FrameMap FrameInputs Global Module
open scoped Classical

variable {α β ι : Type} [Fintype α] [Fintype β] {a : ι → ℕ} {i : ι}
    {P : Flag ℂ α β a i}

def Separated (P : Flag ℂ α β a i) : Prop :=
  ∃ b c : OneInput.Base P, ∀ H : Solutions (Fintype.card α) (underlying b.val),
    H.val ⊓ (c.val i).toSubmodule = ⊥

theorem Clean.separated {x v : TgtIdx α β a → ℂ} (clean : Clean i x v)
    (h : Adapted i x v) : Separated (flagOf i x v h) := by
  refine ⟨⟨_,member_belongs i x v h (some 0)⟩,⟨_,member_belongs i x v h none⟩,?_⟩
  change ∀ H : Solutions (Fintype.card α) (planes (family i x v (some 0))),
    H.val ⊓ planes (family i x v none) i = ⊥
  rw [family_zero]
  exact clean.separate h

theorem stationary_eq (b : OneInput.Base P) {j : ι} (hj : j ≠ i) :
    (b.val j).toSubmodule = W P j := by
  rw [W,dite_eq_right hj]
  exact b.property.2.2 ⟨j,hj⟩

theorem at_member (H : Solutions (Fintype.card α) (W P)) (b : OneInput.Base P)
    (h : Meets H.val (b.val i).toSubmodule) :
    ∀ j, Meets H.val (underlying b.val j) := by
  intro j
  by_cases hj : j = i
  · subst j
    exact h
  change Meets H.val (b.val j).toSubmodule
  rw [stationary_eq b hj]
  exact H.property.2 j

theorem lies_over (H : Solutions (Fintype.card α) (W P)) :
    ∃ b : OneInput.Base P, ∀ j, Meets H.val (underlying b.val j) := by
  obtain ⟨x,v,h,rfl⟩ := flagOf_surjective P
  have meet := H.property.2 i
  rw [W,dite_eq_left rfl] at meet
  obtain ⟨z,hz,m,n⟩ := meet
  change z ∈ LinearMap.range (extended x v i) at hz
  obtain ⟨⟨b,c,w⟩,rfl⟩ := hz
  have ex : ∃ (t : Option ℂ) (r : ℂ), PenFlag.coord t r w = (b,c,w) := by
    by_cases hc : c = 0
    · exact ⟨none,b,by rw [hc]; rfl⟩
    · exact ⟨some (b/c),c,by simp [PenFlag.coord,mul_div_cancel₀ _ hc]⟩
  obtain ⟨t,r,eq⟩ := ex
  refine ⟨⟨_,member_belongs i x v h t⟩,at_member H _ ⟨_,?_,m,n⟩⟩
  change extended x v i (b,c,w) ∈ planes (family i x v t) i
  exact ⟨(r,w),by rw [family_apply,eq]⟩

theorem Separated.missed (sep : Separated P) (H : Solutions (Fintype.card α) (W P)) :
    ∃ b : OneInput.Base P, H.val ⊓ (b.val i).toSubmodule = ⊥ := by
  obtain ⟨b,c,h⟩ := sep
  by_cases meet : Meets H.val (b.val i).toSubmodule
  · exact ⟨c,h ⟨H.val,H.property.1,at_member H b meet⟩⟩
  refine ⟨b,eq_bot_iff.mpr ?_⟩
  rintro x ⟨hx,hb⟩
  exact Classical.byContradiction fun hn => meet ⟨x,hb,hx,hn⟩

theorem Separated.avoids (sep : Separated P) (H : Solutions (Fintype.card α) (W P)) :
    H.val ⊓ P.lo = ⊥ := by
  obtain ⟨b,hb⟩ := sep.missed H
  exact eq_bot_iff.mpr ((inf_le_inf_left _ b.property.1.le).trans hb.le)

theorem Separated.upper_line (sep : Separated P) (H : Solutions (Fintype.card α) (W P)) :
    finrank ℂ (H.val ⊓ P.hi : Submodule ℂ _) = 1 := by
  obtain ⟨b,hb⟩ := sep.missed H
  let K := (b.val i).toSubmodule
  let L := H.val ⊓ P.hi
  have lt : K < P.hi := b.property.2.1
  have bot : L ⊓ K = ⊥ := eq_bot_iff.mpr ((inf_le_inf_right _ inf_le_left).trans hb.le)
  have rank := L.finrank_sup_add_finrank_inf_eq K
  rw [bot,finrank_bot] at rank
  have bound := Submodule.finrank_mono (show L ⊔ K ≤ P.hi from sup_le inf_le_right lt.le)
  have lower := Submodule.finrank_lt_finrank_of_lt (show P.lo < K from b.property.1)
  have pos : 0 < finrank ℂ L := by
    have h := H.property.2 i
    rw [W,dite_eq_left rfl] at h
    obtain ⟨z,hz,m,n⟩ := h
    exact finrank_pos_iff_exists_ne_zero.mpr ⟨⟨z,m,hz⟩,fun e => n (congrArg Subtype.val e)⟩
  rw [P.dim_lo] at lower
  rw [P.dim_hi] at bound
  change finrank ℂ L = 1
  omega

theorem Separated.lines [Fintype ι] {d : ℕ} (sep : Separated P)
    (pencil : PencilTheorem P d) (H : Solutions (Fintype.card α) (W P)) (j : ι) :
    finrank ℂ (H.val ⊓ W P j : Submodule ℂ _) = 1 := by
  by_cases hj : j = i
  · subst j
    rw [W,dite_eq_left rfl]
    exact sep.upper_line H
  obtain ⟨b,hb⟩ := lies_over H
  let G : Solutions (Fintype.card α) (underlying b.val) := ⟨H.val,H.property.1,hb⟩
  rw [← stationary_eq b hj]
  by_cases ht : Analytic.Transverse (a:=a) b.val
  · exact (ht G).1 j
  · exact (pencil.simple b ht).2.1.2.1 G j

end Schubert.BCut
