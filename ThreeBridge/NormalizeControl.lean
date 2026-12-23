module

public import ThreeBridge.Normalize

/-!
# Why normalization needs a split inclusion

A field-valued image loses ambient coordinates in the nilradical. This
can hide a kernel of projection when the inclusion fails to split.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Affine

open DualNumber

/-- Over any nonreduced algebra the first block plus nilpotents in the
second block has the expected field images and a nonzero projection kernel. -/
theorem front_counterexample_of_nilpotent (L J S : Type*) [Field L]
    {B : Type*} [CommRing B] [Algebra L B] [Nonempty S]
    {b : B} (hb : IsNilpotent b) (hne : b ≠ 0) :
    ∃ W : Submodule B ((J ⊕ S) → B),
      (∀ φ : B →ₐ[L] L, Function.Bijective ((front J S L).domRestrict (fiberPlane W φ))) ∧
      ¬ Function.Injective ((front J S B).domRestrict W) := by
  let W : Submodule B ((J ⊕ S) → B) :=
    { carrier := {w | ∀ s : S, w (.inr s) ∈ nilradical B}
      zero_mem' := fun _ ↦ (nilradical B).zero_mem
      add_mem' := fun hu hv s ↦ (nilradical B).add_mem (hu s) (hv s)
      smul_mem' := fun c _ hw s ↦ (nilradical B).smul_mem c (hw s) }
  refine ⟨W, ?_, ?_⟩
  · intro φ
    have hz (v : fiberPlane W φ) (s : S) : v.val (.inr s) = 0 := by
      obtain ⟨w, hw, he⟩ := (mem_fiberPlane_iff W φ v.val).mp v.property
      rw [← he]
      exact ((mem_nilradical.mp (hw s)).map φ).eq_zero
    constructor
    · intro u v he
      apply Subtype.ext
      funext i
      cases i with
      | inl j => exact congrFun he j
      | inr s => exact (hz u s).trans (hz v s).symm
    · intro x
      let w : J ⊕ S → B := Sum.elim (algebraMap L B ∘ x) 0
      have hw : w ∈ W := fun _ ↦ (nilradical B).zero_mem
      exact ⟨⟨φ ∘ w, Submodule.subset_span ⟨w, hw, rfl⟩⟩, funext fun j ↦ φ.commutes (x j)⟩
  · intro hi
    let w : W := ⟨Sum.elim 0 (fun _ ↦ b), fun _ ↦ mem_nilradical.mpr hb⟩
    have he : w = 0 := hi rfl
    obtain ⟨s⟩ := ‹Nonempty S›
    exact hne (congrFun (congrArg Subtype.val he) (.inr s))

/-- The obstruction occurs over the finite dual-number algebra even for
an algebraically closed base field, in every positive codimension. -/
theorem front_counterexample_dualNumber (L J S : Type*) [Field L] [IsAlgClosed L]
    [Fintype J] [Fintype S] [Nonempty S] :
    Module.Finite L (DualNumber L) ∧
    ∃ W : Submodule (DualNumber L) ((J ⊕ S) → DualNumber L),
      (∀ φ : DualNumber L →ₐ[L] L, Function.Bijective
        ((front J S L).domRestrict (fiberPlane W φ))) ∧
      ¬ Function.Injective ((front J S (DualNumber L)).domRestrict W) ∧
      ¬ ∃ W', IsCompl W W' := by
  let e : (L × L) ≃ₗ[L] DualNumber L :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ (x.fst, x.snd)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let hf : Module.Finite L (DualNumber L) := Module.Finite.equiv e
  have hne : (ε : DualNumber L) ≠ 0 := fun he ↦
    one_ne_zero (congrArg TrivSqZeroExt.snd he : (1 : L) = 0)
  obtain ⟨W, hW, hi⟩ := front_counterexample_of_nilpotent L J S ⟨2, eps_pow_two⟩ hne
  exact ⟨hf, W, hW, hi, fun hc ↦ hi (front_bijective_of_fibers W hc hW).1⟩

end ThreePlane.Affine
