module

public import Schubert.BGenSmooth

@[expose] public section

/-! # Recovering the pencil member from the relaxed solution -/

noncomputable section
namespace Schubert.BGen
open Intrinsic PenFlag PenMember OneInput Global Analytic Module BCut
open scoped Classical

variable {α β ι : Type} [Fintype α] [Fintype β] {a : ι → ℕ} {i : ι}
  {P : Flag ℂ α β a i}

structure Clean (P : Flag ℂ α β a i) : Prop where
  avoids : ∀ H : Solutions (Fintype.card α) (W P), H.val ⊓ P.lo = ⊥
  lines : ∀ H : Solutions (Fintype.card α) (W P), ∀ j,
    finrank ℂ (H.val ⊓ W P j : Submodule ℂ _) = 1

omit [Fintype α] in
theorem Wi (P : Flag ℂ α β a i) : W P i = P.hi := by
  rw [W,dite_eq_left (show i = i from rfl)]

omit [Fintype α] in
theorem Wdim (pos : ∀ j, 0 < a j) (cap : ∀ j, a j ≤ Fintype.card β)
    (P : Flag ℂ α β a i) (j : ι) :
    finrank ℂ (W P j) + reduced a i j = Fintype.card β + 1 := by
  have := pos j
  have := cap j
  by_cases h : j = i
  · subst j
    rw [Wi,P.dim_hi,reduced,ite_eq_left (show i=i from rfl)]
    omega
  rw [W,dite_eq_right h,P.dim_fixed,reduced,ite_eq_right h]
  change 1 + (Fintype.card β - a j) + a j = _
  omega

theorem Wle (P : Flag ℂ α β a i) (B : Base P) (j : ι) (hj : j ≠ i) :
    W P j = underlying B.val j := by
  rw [W,dite_eq_right hj]
  exact (B.property.2.2 ⟨j,hj⟩).symm

theorem Clean.outside (C : Clean P) (H : Solutions (Fintype.card α) (W P))
    {v : Ambient ℂ α β} (mem : v ∈ H.val) (nv : v ≠ 0) : v ∉ P.lo := by
  intro h
  have he : v ∈ H.val ⊓ P.lo := ⟨mem,h⟩
  rw [C.avoids H] at he
  exact nv he

theorem hi_extension (P : Flag ℂ α β a i) {x : Ambient ℂ α β}
    (mem : x ∈ P.hi) (nx : x ∉ P.lo) :
    P.lo < P.lo ⊔ Submodule.span ℂ {x} ∧ P.lo ⊔ Submodule.span ℂ {x} < P.hi := by
  have le : P.lo ⊔ Submodule.span ℂ {x} ≤ P.hi :=
    sup_le P.lt.le (by rw [Submodule.span_singleton_le_iff_mem]; exact mem)
  have hdim := Submodule.finrank_sup_span_singleton nx
  have h1 := P.dim_lo
  have h2 := P.dim_hi
  exact ⟨lt_of_le_of_ne le_sup_left (fun e => by rw [← e] at hdim; omega),
    lt_of_le_of_ne le (fun e => by rw [e] at hdim; omega)⟩

theorem through (P : Flag ℂ α β a i) (B : Base P) {x : Ambient ℂ α β}
    (mem : x ∈ underlying B.val i) (nx : x ∉ P.lo) :
    underlying B.val i = P.lo ⊔ Submodule.span ℂ {x} := by
  have less := Submodule.finrank_lt_finrank_of_lt B.property.2.1
  have le : P.lo ⊔ Submodule.span ℂ {x} ≤ underlying B.val i :=
    sup_le B.property.1.le (by rw [Submodule.span_singleton_le_iff_mem]; exact mem)
  apply (Submodule.eq_of_le_of_finrank_le le _).symm
  rw [Submodule.finrank_sup_span_singleton nx,P.dim_lo]
  rw [P.dim_hi] at less
  exact Nat.le_of_lt_succ less

theorem member_of_hi (P : Flag ℂ α β a i) {x : Ambient ℂ α β}
    (mem : x ∈ P.hi) (nx : x ∉ P.lo) :
    ∃ B : Base P, x ∈ underlying B.val i := by
  obtain ⟨y,v,h,rfl⟩ := flagOf_surjective P
  let L := (flagOf i y v h).lo ⊔ Submodule.span ℂ {x}
  have hr : L ∈ Set.range (fun t => planes (family i y v t) i) := by
    rw [flagOf_range i y v h]
    exact hi_extension _ mem nx
  obtain ⟨t,eq⟩ := hr
  refine ⟨⟨_,member_belongs i y v h t⟩,?_⟩
  change x ∈ planes (family i y v t) i
  change planes (family i y v t) i = L at eq
  rw [eq]
  exact (le_sup_right : Submodule.span ℂ {x} ≤ L) (Submodule.mem_span_singleton_self x)

theorem Clean.bijective (C : Clean P) : Function.Bijective (relax P) := by
  constructor
  · intro z u e
    have he : z.val.2.toSubmodule = u.val.2.toSubmodule := congrArg Subtype.val e
    obtain ⟨x,hx,hz,nx⟩ := z.property i
    have ne := C.outside (relax P z) hz nx
    have hu := original_mem P u (C.lines (relax P u)) i x (he ▸ hz) (included P z.val.1 i hx)
    refine Subtype.ext (Prod.ext (Subtype.ext (funext fun j => ?_)) (Grassmannian.ext he))
    apply Grassmannian.ext
    by_cases h : j = i
    · subst j
      exact (through P z.val.1 hx ne).trans (through P u.val.1 hu ne).symm
    exact (Wle P z.val.1 j h).symm.trans (Wle P u.val.1 j h)
  · intro H
    obtain ⟨x,hx,hH,nx⟩ := H.property.2 i
    rw [Wi] at hx
    obtain ⟨B,hB⟩ := member_of_hi P hx (C.outside H hH nx)
    have sol : ∀ j, Meets H.val (underlying B.val j) := by
      intro j
      by_cases e : j = i
      · subst j
        exact ⟨x,hB,hH,nx⟩
      rw [← Wle P B j e]
      exact H.property.2 j
    exact ⟨((allSolutions P B).symm ⟨H.val,H.property.1,sol⟩).val,rfl⟩

/-- Cut the actual total space, then forget the pencil parameter. -/
def cut (P : Flag ℂ α β a i) (T : Submodule ℂ (Ambient ℂ α β)) : Set (Total P) :=
  {z | Meets z.val.2.toSubmodule T}

theorem Clean.cut_count {κ : Type} [Fintype κ] (C : Clean P)
    {T : Submodule ℂ (Ambient ℂ α β)} {U : κ → Submodule ℂ (Ambient ℂ α β)}
    {c : κ → ℕ} (ct : Counted c U)
    (iff : ∀ H : Submodule ℂ (Ambient ℂ α β), (∀ j, Meets H (U j)) ↔
      (∀ j, Meets H (W P j)) ∧ Meets H T) :
    (cut P T).Finite ∧ (cut P T).ncard = Presentation.number (Fintype.card α) (Fintype.card β) c := by
  let e := Equiv.ofBijective (relax P) C.bijective
  let f : ↥(cut P T) ≃ Solutions (Fintype.card α) U := {
    toFun := fun z => ⟨(e z.val).val,(e z.val).property.1,
      (iff _).mpr ⟨(e z.val).property.2,z.property⟩⟩
    invFun := fun H =>
      let a : Solutions (Fintype.card α) (W P) := ⟨H.val,H.property.1,((iff _).mp H.property.2).1⟩
      ⟨e.symm a,show Meets (e (e.symm a)).val T by rw [e.apply_symm_apply]; exact
        ((iff _).mp H.property.2).2⟩
    left_inv := fun z => Subtype.ext (e.symm_apply_apply z.val)
    right_inv := fun H => by
      let p : Solutions (Fintype.card α) (W P) := ⟨H.val,H.property.1,((iff _).mp H.property.2).1⟩
      apply Subtype.ext
      change (e (e.symm p)).val = H.val
      rw [e.apply_symm_apply] }
  have h := ct.finite
  exact ⟨Set.finite_coe_iff.mp (Finite.of_equiv _ f.symm),
    (Nat.card_congr f).trans ct.count⟩

end Schubert.BGen
