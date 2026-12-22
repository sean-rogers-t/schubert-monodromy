module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Closed subschemes cut out by functorial affine equations

The equations are allowed to depend on the affine test point, provided that
their ideal commutes with every ring change. No quasi-separatedness or
quasi-compactness hypothesis on the ambient scheme or the test map is used.
-/

@[expose] public section
noncomputable section
namespace Schubert.Global

open CategoryTheory AlgebraicGeometry

universe u

variable (X : Scheme.{u}) (J : ∀ R : CommRingCat.{u}, (Spec R ⟶ X) → Ideal R)
  (compat : ∀ {R S : CommRingCat.{u}} (φ : R ⟶ S) (x : Spec R ⟶ X),
    Ideal.map φ.hom (J R x) = J S (Spec.map φ ≫ x))

set_option backward.isDefEq.respectTransparency false in
private def ruleIdeal : X.IdealSheafData where
  ideal U := J _ U.property.fromSpec
  map_ideal_basicOpen U f := by
    rw [compat, U.property.map_fromSpec (X.affineBasicOpen f).property]
    rfl

private lemma affine_neighborhood {T : Scheme.{u}} {V : T.Opens}
    {p : T} (hp : p ∈ V) : ∃ W : T.affineOpens, p ∈ W.val ∧ W.val ≤ V := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hpW, hWV⟩ :=
    T.isBasis_affineOpens.exists_subset_of_mem_open hp V.isOpen
  exact ⟨⟨W, hW⟩, hpW, hWV⟩

include compat in
set_option backward.isDefEq.respectTransparency false in
private lemma rule_appLE {R : CommRingCat.{u}} (x : Spec R ⟶ X)
    (U : X.affineOpens) (V : (Spec R).affineOpens) (h : V.val ≤ x ⁻¹ᵁ U.val) :
    (ruleIdeal X J compat).ideal U ≤ RingHom.ker (x.appLE U V h).hom ↔
      J R x ≤ RingHom.ker ((Scheme.ΓSpecIso R).inv ≫
        (Spec R).presheaf.map (homOfLE (show V.val ≤ ⊤ from le_top)).op).hom := by
  rw [← Ideal.map_eq_bot_iff_le_ker, ← Ideal.map_eq_bot_iff_le_ker]
  change Ideal.map _ (J _ U.property.fromSpec) = ⊥ ↔ _
  rw [compat, IsAffineOpen.SpecMap_appLE_fromSpec x U.property V.property h,
    compat, Spec.map_comp, Category.assoc]
  have eq := (isAffineOpen_top (Spec R)).map_fromSpec V.property (homOfLE le_top).op
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at eq
  rw [← Category.assoc, eq]


set_option backward.isDefEq.respectTransparency false in
private lemma rule_kernel {R : CommRingCat.{u}} (x : Spec R ⟶ X) :
    ruleIdeal X J compat ≤ x.ker ↔ J R x = ⊥ := by
  constructor
  · intro hk
    apply le_bot_iff.mp
    intro a ha
    change a = 0
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv).1
    rw [map_zero]
    apply (Spec R).IsSheaf.section_ext
    intro p _
    obtain ⟨U, hU, _⟩ := affine_neighborhood (T := X) (V := ⊤)
      (show x p ∈ (⊤ : X.Opens) from trivial)
    obtain ⟨V, hp, h⟩ := affine_neighborhood (T := Spec R) (V := x ⁻¹ᵁ U.val) hU
    refine ⟨V.val, le_top, hp, ?_⟩
    rw [map_zero]
    have hh : (ruleIdeal X J compat).ideal U ≤ RingHom.ker (x.appLE U V h).hom := by
      intro b hb
      have hb' := RingHom.mem_ker.mp (x.ideal_ker_le U (hk U hb))
      rw [RingHom.mem_ker, Scheme.Hom.appLE, CommRingCat.hom_comp,
        RingHom.comp_apply, hb', map_zero]
    exact RingHom.mem_ker.mp ((rule_appLE X J compat x U V h).mp hh ha)
  · intro hJ
    refine Scheme.IdealSheafData.le_ofIdeals_iff.mpr fun U b hb ↦ ?_
    rw [RingHom.mem_ker]
    apply (Spec R).IsSheaf.section_ext
    intro p hp
    obtain ⟨V, hpV, h⟩ := affine_neighborhood (T := Spec R) (V := x ⁻¹ᵁ U.val) hp
    refine ⟨V.val, h, hpV, ?_⟩
    rw [map_zero]
    have hh := (rule_appLE X J compat x U V h).mpr (by rw [hJ]; exact bot_le)
    exact RingHom.mem_ker.mp (hh hb)

include compat in
/-- An affine ideal rule compatible with scalar change cuts out a closed
subscheme. The criterion applies to arbitrary affine tests, including tests
whose images are not contained in a single affine chart. -/
theorem closed_rule :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ X), IsClosedImmersion i ∧
      ∀ (R : CommRingCat.{u}) (x : Spec R ⟶ X),
        (∃ y : Spec R ⟶ Z, y ≫ i = x) ↔ J R x = ⊥ := by
  let I := ruleIdeal X J compat
  refine ⟨I.subscheme, I.subschemeι, inferInstance, fun R x ↦ ?_⟩
  rw [← rule_kernel X J compat x]
  change _ ↔ I ≤ x.ker
  conv_rhs => rw [← I.ker_subschemeι]
  constructor
  · rintro ⟨y, rfl⟩
    exact y.le_ker_comp I.subschemeι
  · intro hk
    exact ⟨IsClosedImmersion.lift I.subschemeι x hk,
      IsClosedImmersion.lift_fac I.subschemeι x hk⟩

end Schubert.Global
