module

public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.LocalAtTarget
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-! # Constant finite fibers of an open map

Separate the points above a base point by disjoint neighborhoods.
Nearby fibers meet every neighborhood by openness. Equality of the
cardinalities leaves no extra points outside them. This works also
for cardinality zero and needs no compactness assumption.
-/

namespace Schubert.Analytic
open Set Topology

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

theorem closed_of_constant [T2Space E] (f : E → B) (h : IsOpenMap f) (d : ℕ)
    (count : ∀ b : B, Finite {x // f x = b} ∧ Nat.card {x // f x = b} = d) :
    IsClosedMap f := by
  classical
  intro s hs
  rw [← isOpen_compl_iff,isOpen_iff_forall_mem_open]
  intro b hb
  let F (y : B) := f ⁻¹' ({y} : Set B)
  have fin (y : B) : Finite (F y) := (count y).1
  have card (y : B) : Nat.card (F y) = d := (count y).2
  obtain ⟨V,hV,disj⟩ := Set.Finite.t2_separation (s:=F b) (fin b)
  let U := ⋂ x : F b, f '' (V x.val ∩ sᶜ)
  refine ⟨U,?_,isOpen_iInter_of_finite fun x => h _ ((hV x.val).2.inter hs.isOpen_compl),?_⟩
  · intro y hy
    choose u hu using fun x : F b => mem_iInter.mp hy x
    let p (x : F b) : F y := ⟨u x,(hu x).2⟩
    have inj : Function.Injective p := by
      intro x z eq
      apply Subtype.ext
      apply disj.elim x.property z.property
      intro hd
      have e : u x = u z := congrArg Subtype.val eq
      exact disjoint_left.mp hd (e ▸ (hu x).1.1) (hu z).1.1
    let := Fintype.ofFinite (F b)
    let := Fintype.ofFinite (F y)
    have eq : Fintype.card (F b) = Fintype.card (F y) := by
      rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,card,card]
    have sur := (Finite.injective_iff_surjective_of_equiv (f:=p)
      (Fintype.equivOfCardEq eq)).mp inj
    rintro ⟨t,ht,et⟩
    obtain ⟨x,hx⟩ := sur ⟨t,et⟩
    have e : u x = t := congrArg Subtype.val hx
    exact (hu x).1.2 (e.symm ▸ ht)
  · apply mem_iInter.mpr
    intro x
    exact ⟨x.val,⟨(hV _).1,fun hx => hb ⟨_,hx,x.property⟩⟩,x.property⟩

/-- Exchange two nested subtypes to restrict an open embedding at
both the source and target. There is no openness requirement on `s`. -/
theorem restrict_openEmbedding {f : E → B} (s : Set B) {U : Set E}
    (h : IsOpenEmbedding (U.domRestrict f)) :
    IsOpenEmbedding ((Subtype.val ⁻¹' U : Set (f ⁻¹' s)).domRestrict (s.restrictPreimage f)) := by
  let e : (Subtype.val ⁻¹' U : Set (f ⁻¹' s)) ≃ₜ ((U.domRestrict f) ⁻¹' s) :=
    { toFun := fun x => ⟨⟨x.val.val,x.property⟩,x.val.property⟩
      invFun := fun x => ⟨⟨x.val.val,x.property⟩,x.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _).subtype_mk _
      continuous_invFun := ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _).subtype_mk _ }
  exact (h.restrictPreimage s).comp e.isOpenEmbedding

end Schubert.Analytic
