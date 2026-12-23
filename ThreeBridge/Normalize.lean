module

public import ThreePlane.ChartFunctor
public import ThreeCover.OneDouble

/-!
# Normalization of a family on a common graph chart

Projection of a direct summand onto the front coordinates is an isomorphism
if it is one on every rational fiber over an algebraically closed field.
The algebra of the family may have nilpotents. Finite type suffices.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Affine

open Module LocalLength

variable {L B I J S : Type*} [Field L] [CommRing B] [Algebra L B]

/-- Specialization as a subspace of the ambient coordinate space, in the
same convention as `chartPlaneEquiv_natural`. -/
def fiberPlane (W : Submodule B (I → B)) (φ : B →ₐ[L] L) : Submodule L (I → L) :=
  Submodule.span L ((fun v : I → B ↦ φ ∘ v) '' (W : Set (I → B)))

/-- A rational specialization admits a vector lift because constants lift. -/
theorem mem_fiberPlane_iff (W : Submodule B (I → B)) (φ : B →ₐ[L] L) (x : I → L) :
    x ∈ fiberPlane W φ ↔ ∃ w ∈ W, φ ∘ w = x := by
  refine ⟨fun hx ↦ ?_, fun h ↦ Submodule.subset_span h⟩
  refine Submodule.span_induction (p := fun y _ ↦ ∃ w ∈ W, φ ∘ w = y)
    (fun _ h ↦ h) ?_ ?_ ?_ hx
  · exact ⟨0, W.zero_mem, funext fun _ ↦ map_zero φ⟩
  · rintro _ _ _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u + v, W.add_mem hu hv, funext fun i ↦ map_add φ (u i) (v i)⟩
  · rintro a _ _ ⟨v, hv, rfl⟩
    refine ⟨algebraMap L B a • v, W.smul_mem _ hv, ?_⟩
    funext i
    change φ (algebraMap L B a * v i) = a * φ (v i)
    rw [map_mul, φ.commutes]
    rfl

variable [IsAlgClosed L] [Algebra.FiniteType L B]

/-- If a submodule of a finite free module fills every rational fiber, it
is the entire module. Apply Nakayama to the cokernel at a point containing
its annihilator. -/
theorem eq_top_of_full_fibers [Fintype I] (U : Submodule B (I → B))
    (h : ∀ φ : B →ₐ[L] L, ∀ x : I → B, ∃ y ∈ U, φ ∘ y = φ ∘ x) : U = ⊤ := by
  apply Submodule.Quotient.subsingleton_iff.mp
  apply (annihilator_eq_top_iff (R := B)).mp
  by_contra hne
  obtain ⟨φ, hφ⟩ := Cover.exists_augmentation_over (Ω := L) _ hne
  let N : Submodule B ((I → B) ⧸ U) := ⊤
  have hn : N ≤ augIdeal φ • N := by
    intro z _
    obtain ⟨x, rfl⟩ := U.mkQ_surjective z
    obtain ⟨y, hy, he⟩ := h φ x
    have hy0 : U.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero U).mpr hy
    rw [← sub_zero (U.mkQ x), ← hy0, ← map_sub,
      ← (Pi.basisFun B I).sum_repr (x - y), map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul, Pi.basisFun_repr]
    refine Submodule.smul_mem_smul ?_ Submodule.mem_top
    change φ (x i - y i) = 0
    rw [map_sub, sub_eq_zero]
    exact (congrFun he i).symm
  obtain ⟨s, hs, hkill⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (augIdeal φ) N Module.Finite.fg_top hn
  have hz : φ s = 0 := hφ (mem_annihilator.mpr fun z ↦ hkill z Submodule.mem_top)
  change φ (s - 1) = 0 at hs
  rw [map_sub, hz, map_one, sub_eq_zero] at hs
  exact zero_ne_one hs

variable [Fintype J]

/-- Surjectivity on fibers suffices for surjectivity of projection even for
an arbitrary submodule. -/
theorem front_surjective_of_fibers (W : Submodule B ((J ⊕ S) → B))
    (h : ∀ φ : B →ₐ[L] L, Function.Surjective
      ((front J S L).domRestrict (fiberPlane W φ))) :
    Function.Surjective ((front J S B).domRestrict W) := by
  apply LinearMap.range_eq_top.mp
  apply eq_top_of_full_fibers (L := L)
  intro φ x
  obtain ⟨⟨v, hv⟩, he⟩ := h φ (φ ∘ x)
  obtain ⟨w, hw, rfl⟩ := (mem_fiberPlane_iff W φ v).mp hv
  exact ⟨front J S B w, ⟨⟨w, hw⟩, rfl⟩, he⟩

/-- The whole split family lies in the graph open once every rational
fiber does. A section of projection together with a complement of W spans
the ambient module fiberwise, hence also over B. -/
theorem front_bijective_of_fibers [Fintype S] (W : Submodule B ((J ⊕ S) → B))
    (hsplit : ∃ W', IsCompl W W')
    (h : ∀ φ : B →ₐ[L] L, Function.Bijective
      ((front J S L).domRestrict (fiberPlane W φ))) :
    Function.Bijective ((front J S B).domRestrict W) := by
  let f := (front J S B).domRestrict W
  have hf := front_surjective_of_fibers W (fun φ ↦ (h φ).2)
  refine ⟨?_, hf⟩
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  obtain ⟨W', hc⟩ := hsplit
  have ht : (W.subtype.comp g).range ⊔ W' = ⊤ := by
    apply eq_top_of_full_fibers (L := L)
    intro φ x
    obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.mp
      (show x ∈ W ⊔ W' by rw [hc.sup_eq_top]; exact Submodule.mem_top)
    let y := g (front J S B w)
    have he : φ ∘ y.val = φ ∘ w := by
      apply congrArg Subtype.val ((h φ).1
        (a₁ := ⟨_, Submodule.subset_span ⟨y.val, y.property, rfl⟩⟩)
        (a₂ := ⟨_, Submodule.subset_span ⟨w, hw, rfl⟩⟩) ?_)
      exact congrArg (fun u ↦ φ ∘ u) (LinearMap.congr_fun hg (front J S B w))
    refine ⟨y.val + z, Submodule.mem_sup.mpr ⟨_, ⟨_, rfl⟩, z, hz, rfl⟩, ?_⟩
    funext i
    change φ (y.val i + z i) = φ (w i + z i)
    rw [map_add, map_add, show φ (y.val i) = φ (w i) from congrFun he i]
  have hleft (w : W) : g (f w) = w := by
    obtain ⟨_, ⟨x, rfl⟩, z, hz, he⟩ := Submodule.mem_sup.mp
      (show w.val ∈ (W.subtype.comp g).range ⊔ W' by rw [ht]; exact Submodule.mem_top)
    have hw : z ∈ W := by
      rw [eq_sub_of_add_eq' he]
      exact W.sub_mem w.property (g x).property
    rw [Submodule.disjoint_def.mp hc.disjoint z hw hz, add_zero] at he
    have hw' : g x = w := Subtype.ext he
    rw [← hw', show f (g x) = x from LinearMap.congr_fun hg x]
  exact Function.LeftInverse.injective hleft

end ThreePlane.Affine
