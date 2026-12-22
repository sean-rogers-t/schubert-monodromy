module

public import Mathlib.AlgebraicGeometry.Birational.Birational

@[expose] public section

/-!
# A dense section over an open

A dense morphism into a reduced separated X that lies over an open
immersion V → Y must itself be an open immersion. The proof uses the
pullback of V to X and agrees with the given section on a dense set.
-/

noncomputable section
namespace Schubert.RedClosure
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u
variable {W X Y Z : Scheme.{u}}

theorem dominant_left (f : W ⟶ X) (i : X ⟶ Y) [IsOpenImmersion i]
    [IsDominant (f ≫ i)] : IsDominant f := by
  rw [isDominant_iff,denseRange_iff_closure_range,
    i.isEmbedding.closure_eq_preimage_closure_image,← Set.range_comp]
  rw [show i ∘ f = ⇑(f ≫ i) from rfl,(f ≫ i).denseRange.closure_eq,Set.preimage_univ]

theorem dense_section [AlgebraicGeometry.IsReduced X] [X.IsSeparated]
    (f : X ⟶ Y) (j : Z ⟶ Y) [IsOpenImmersion j]
    (g : Z ⟶ X) [IsDominant g] (e : g ≫ f = j) : IsOpenImmersion g := by
  let u := pullback.fst f j
  let v := pullback.snd f j
  let s := pullback.lift g (𝟙 Z) (e.trans (Category.id_comp _).symm)
  have hs : s ≫ u = g := pullback.lift_fst _ _ _
  have h : s ≫ v = 𝟙 Z := pullback.lift_snd _ _ _
  let : IsDominant (s ≫ u) := by rw [hs]; infer_instance
  let := dominant_left s u
  let := isReduced_of_isOpenImmersion u
  have hv : v ≫ s = 𝟙 _ := by
    rw [← cancel_mono u, Category.id_comp]
    apply ext_of_isDominant s
    rw [← Category.assoc,← Category.assoc,h,Category.id_comp]
  let : IsIso s := ⟨v,h,hv⟩
  rw [← hs]
  infer_instance

theorem dominant_generic [IsIntegral X] :
    IsDominant (X.fromSpecStalk (genericPoint X)) := by
  rw [isDominant_iff,denseRange_iff_closure_range,← Set.univ_subset_iff]
  have eq : closure ({genericPoint X} : Set X) = Set.univ := genericPoint_spec X
  rw [← eq]
  exact closure_mono (Set.singleton_subset_iff.mpr ⟨_,Scheme.fromSpecStalk_closedPoint⟩)

theorem dense_at [IsIntegral X] (U : X.Opens) (hu : genericPoint X ∈ U) :
    IsDominant (U.fromSpecStalkOfMem (genericPoint X) hu) := by
  let : IsDominant (U.fromSpecStalkOfMem (genericPoint X) hu ≫ U.ι) := by
    rw [Scheme.Opens.fromSpecStalkOfMem_ι]
    exact dominant_generic
  exact dominant_left _ U.ι

theorem dense_inclusion [IsIntegral X] (U : X.Opens) (hu : genericPoint X ∈ U) :
    IsDominant U.ι := by
  let : IsDominant (U.fromSpecStalkOfMem (genericPoint X) hu ≫ U.ι) := by
    rw [Scheme.Opens.fromSpecStalkOfMem_ι]
    exact dominant_generic
  exact IsDominant.of_comp (U.fromSpecStalkOfMem _ hu) _

end Schubert.RedClosure
