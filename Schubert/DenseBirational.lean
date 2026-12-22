module

public import Schubert.DenseSection

@[expose] public section

/-!
# Generic isomorphisms spread to isomorphic dense opens

The statement is relative to an arbitrary base. First spread one
direction between affine neighborhoods of the generic points. Spread
the inverse to a dense section over a smaller target open. The section
is then a dense open immersion.
-/

noncomputable section
namespace Schubert.RedClosure
open CategoryTheory AlgebraicGeometry

universe u
variable {X Y S : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (sX : X ⟶ S) (sY : Y ⟶ S)
    (i : Spec X.functionField ≅ Spec Y.functionField)
    (e : i.hom ≫ Y.fromSpecStalk (genericPoint Y) ≫ sY =
      X.fromSpecStalk (genericPoint X) ≫ sX)

theorem restrict_point (U V : X.Opens) (h : U ≤ V) (u : genericPoint X ∈ U)
    (v : genericPoint X ∈ V) :
    U.fromSpecStalkOfMem (genericPoint X) u ≫ X.homOfLE h =
      V.fromSpecStalkOfMem (genericPoint X) v := by
  rw [← cancel_mono V.ι, Category.assoc, Scheme.homOfLE_ι,
    Scheme.Opens.fromSpecStalkOfMem_ι,Scheme.Opens.fromSpecStalkOfMem_ι]

include e in
theorem open_section [LocallyOfFiniteType sX] (U : X.Opens) (V : Y.Opens)
    [IsAffine U] [IsAffine V] (u : genericPoint X ∈ U) (v : genericPoint Y ∈ V)
    (f : U.toScheme ⟶ V.toScheme)
    (ef : U.fromSpecStalkOfMem (genericPoint X) u ≫ f =
      i.hom ≫ V.fromSpecStalkOfMem (genericPoint Y) v) :
    ∃ (W : Y.Opens), genericPoint Y ∈ W ∧
      ∃ (g : W.toScheme ⟶ U.toScheme), IsOpenImmersion g ∧ IsDominant g ∧
        g ≫ U.ι ≫ sX = W.ι ≫ sY ∧ g ≫ f ≫ V.ι = W.ι := by
  let ux := U.fromSpecStalkOfMem (genericPoint X) u
  let vy := V.fromSpecStalkOfMem (genericPoint Y) v
  have inv : (i.inv ≫ ux) ≫ U.ι ≫ sX = Y.fromSpecStalk (genericPoint Y) ≫ sY := by
    rw [Category.assoc,Scheme.Opens.fromSpecStalkOfMem_ι_assoc,← e,Iso.inv_hom_id_assoc]
  obtain ⟨Z,hZ,r,hr,sr⟩ := spread_out_of_isGermInjective' sY (U.ι ≫ sX) _ inv
  let W := Z ⊓ V
  have w : genericPoint Y ∈ W := ⟨hZ,v⟩
  let g := Y.homOfLE (show W ≤ Z from inf_le_left) ≫ r
  let j := Y.homOfLE (show W ≤ V from inf_le_right)
  let wy := W.fromSpecStalkOfMem (genericPoint Y) w
  have gw : wy ≫ g = i.inv ≫ ux := by
    rw [hr,← Category.assoc,restrict_point W Z _ w hZ]
  have jw : wy ≫ j = vy := restrict_point W V _ w v
  let := dense_at U u
  let := dense_at W w
  let : IsDominant (wy ≫ g) := by rw [gw]; infer_instance
  let := IsDominant.of_comp wy g
  have eq : g ≫ f = j := by
    apply ext_of_isDominant wy
    rw [← Category.assoc,gw,Category.assoc,ef,Iso.inv_hom_id_assoc,jw]
  refine ⟨W,w,g,dense_section f j g eq,inferInstance,?_,?_⟩
  · rw [Category.assoc,sr,Scheme.homOfLE_ι_assoc]
  · rw [← Category.assoc,eq,Scheme.homOfLE_ι]

include e in
theorem birational [LocallyOfFiniteType sX] [LocallyOfFiniteType sY] :
    Scheme.BirationalOver sX sY := by
  obtain ⟨_,⟨V : Y.Opens,hV,rfl⟩,v,-⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint Y)) isOpen_univ
  let vy := V.fromSpecStalkOfMem (genericPoint Y) v
  have ev : (i.hom ≫ vy) ≫ V.ι ≫ sY = X.fromSpecStalk (genericPoint X) ≫ sX := by
    rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι_assoc,e]
  obtain ⟨Z,hZ,F,hF,-⟩ := spread_out_of_isGermInjective' sX (V.ι ≫ sY) _ ev
  obtain ⟨U,u,hU,le,-⟩ := X.exists_le_and_germ_injective _ Z hZ
  let f := X.homOfLE le ≫ F
  have ef : U.fromSpecStalkOfMem (genericPoint X) u ≫ f = i.hom ≫ vy := by
    rw [hF,← Category.assoc,restrict_point U Z _ u hZ]
  let : IsAffine U := hU
  let : IsAffine V := hV
  obtain ⟨W,w,g,_,_,es,-⟩ := open_section sX sY i e U V u v f ef
  let := dense_inclusion U u
  let := dense_inclusion W w
  exact ((g ≫ U.ι).birationalOver sX (W.ι ≫ sY) ((Category.assoc ..).trans es)).symm.trans
    (W.ι.birationalOver sY _ rfl)

end Schubert.RedClosure
