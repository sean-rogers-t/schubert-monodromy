module

public import Schubert.WitnessLift

@[expose] public section

/-! # On a line intersection, based lifts are actual lifts of the marked point

Reduction of the input and solution planes already determines reduction
of every mark. Here both vertical equalities in the lifting square are
equalities of scheme morphisms.
-/

noncomputable section
namespace Schubert.Witness
open AlgebraicGeometry CategoryTheory FrameMap GrassIncidence Descent Global

universe u

/-- Unique lifting across each augmented nilpotent thickening of a field point. -/
def LiftsAt {X Y : Scheme.{u}} (f : X ⟶ Y) {K : Type u} [Field K]
    (x : Spec ↧K ⟶ X) : Prop :=
  ∀ (R : Type u) [CommRing R] [Algebra K R] (ρ : R →ₐ[K] K),
    IsNilpotent (RingHom.ker ρ.toRingHom) →
    ∀ y : Spec ↧R ⟶ Y, Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ y = x ≫ f →
      ∃! w : Spec ↧R ⟶ X, Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ w = x ∧ w ≫ f = y

variable {α β ι K R : Type u} [Field K] [CommRing R] [Algebra K R]
  [Fintype α] [Fintype β] {a c : ι → ℕ}
  (z : SFrame K α β a) (dim : 0 < Fintype.card α + Fintype.card β)
  (lines : Model.LinePoint z) (D : Model α β c) (x : Spec ↧K ⟶ D.X)
  (hx : (D.source _ x).2.1 = H z.1.1)
  (hy : ∀ i, ((D.source _ x).1 i).toSubmodule = LinearMap.range (frameLin (FrameMap.forget z) i))
  (ρ : R →ₐ[K] K)

include dim lines hx hy in
theorem same_marked_point (w : Spec ↧R ⟶ D.X) :
    Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ w = x ↔
      Reduces ρ (D.source _ w).2.1.toSubmodule (H z.1.1).toSubmodule ∧
      ∀ i, Reduces ρ ((D.source _ w).1 i).toSubmodule
        (LinearMap.range (frameLin (FrameMap.forget z) i)) := by
  let t := mapTotal ρ.toRingHom (D.source _ w)
  let p := D.source _ x
  have unique (b : t.1 = p.1) (h : t.2.1 = p.2.1) : t = p := by
    apply total_ext b h
    intro i
    have eq (q : Total K α β c) (bq : q.1 = p.1) (hq : q.2.1 = p.2.1) :
        (q.2.2 i).val.toSubmodule =
          (H z.1.1).toSubmodule ⊓ LinearMap.range (frameLin (FrameMap.forget z) i) := by
      have le := (q.2.2 i).property
      have hin : (q.1 i).toSubmodule = LinearMap.range (frameLin (FrameMap.forget z) i) := by
        rw [bq]
        exact hy i
      have hs : q.2.1 = H z.1.1 := hq.trans hx
      have le' := le.trans_eq (congrArg₂ (· ⊓ ·) (congrArg Module.Grassmannian.toSubmodule hs) hin)
      exact Submodule.eq_of_le_of_finrank_eq le'
        ((line_dim dim (q.2.2 i).val).trans (lines i).symm)
    exact Module.Grassmannian.ext ((eq t b h).trans (eq p rfl rfl).symm)
  rw [← (D.source ↧K).injective.eq_iff,D.source_nat]
  change t = p ↔ _
  rw [← hx,← mapPlane_eq_iff]
  simp_rw [← hy,← mapPlane_eq_iff]
  exact ⟨fun e => ⟨congrArg (fun v => v.2.1) e, fun i => congrArg (fun v => v.1 i) e⟩,
    fun h => unique (funext h.2) h.1⟩

include hy in
theorem same_target_point (y : Spec ↧R ⟶ D.Y) :
    Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ y = x ≫ D.proj ↔
      ∀ i, Reduces ρ (D.target _ y i).toSubmodule
        (LinearMap.range (frameLin (FrameMap.forget z) i)) := by
  rw [← (D.target ↧K).injective.eq_iff,D.target_nat,D.proj_apply]
  simp_rw [← hy,← mapPlane_eq_iff]
  exact funext_iff

variable [Fintype ι] (e : (ι × β) ≃ Augmented.Out α β ι a)
    (reg : Function.Injective (differential z)) (op : OpenTail z.1.1 (FrameMap.forget z))

include dim lines e reg op in
theorem lift_of_chart {γ : ι → Type u} [∀ i, Fintype (γ i)]
    (s : Splittings K α β (fun i => Fintype.card β - a i) γ)
    (norm : Normalized s (FrameMap.forget z))
    (D : Model α β (fun i => Fintype.card (γ i))) (x : Spec ↧K ⟶ D.X)
    (hx : (D.source _ x).2.1 = H z.1.1)
    (hy : ∀ i, ((D.source _ x).1 i).toSubmodule = LinearMap.range (frameLin (FrameMap.forget z) i)) :
    LiftsAt D.proj x := by
  intro R _ _ ρ nil y h
  let Y : Model.BasedTarget z ρ D := ⟨y,(same_target_point z D x hy ρ y).mp h⟩
  have lift := based_bijective z e reg ρ nil s norm op D dim lines
  obtain ⟨w,hw⟩ := lift.surjective Y
  refine ⟨w.val,⟨(same_marked_point z dim lines D x hx hy ρ _).mpr w.property,
    congrArg Subtype.val hw⟩, ?_⟩
  rintro v ⟨hr,hf⟩
  let V : Model.BasedSource z ρ D := ⟨v,(same_marked_point z dim lines D x hx hy ρ v).mp hr⟩
  have hV : Model.basedProj z ρ D V = Y := Subtype.ext hf
  exact congrArg Subtype.val (lift.injective (hV.trans hw.symm))

/-- Lift the finite coordinate sets into the universe of the test rings. -/
abbrev Complement (K α β : Type u) [Field K] {ι : Type u} (d : ι → ℕ) (i : ι) :=
  ULift.{u} (Co K α β d i)

include dim lines e reg op in
theorem lift_of_injective (inj : ∀ i, Function.Injective (frameLin (FrameMap.forget z) i))
    (D : Model α β (Model.inputRanks α β a)) (x : Spec ↧K ⟶ D.X)
    (hx : (D.source _ x).2.1 = H z.1.1)
    (hy : ∀ i, ((D.source _ x).1 i).toSubmodule = LinearMap.range (frameLin (FrameMap.forget z) i)) :
    LiftsAt D.proj x := by
  let d := fun i => Fintype.card β - a i
  let γ := Complement K α β d
  let s : Splittings K α β d γ := fun i =>
    (GrassGraph.adapted _ (inj i)).trans
      ((LinearEquiv.refl K _).prodCongr (LinearEquiv.funCongrLeft K K Equiv.ulift))
  have norm : Normalized s (FrameMap.forget z) := by
    intro i
    apply LinearMap.ext
    intro v
    rw [LinearMap.comp_apply,GrassGraph.proj_apply]
    simp only [s,LinearEquiv.trans_apply,GrassGraph.adapted_apply,LinearEquiv.prodCongr_apply]
    rfl
  have ranks : (fun i => Fintype.card (γ i)) = Model.inputRanks α β a :=
    (funext fun i => Fintype.card_ulift (Co K α β d i)).trans
      (GrassModels.co_ranks K α β a)
  revert D
  rw [← ranks]
  exact lift_of_chart z dim lines e reg op s norm

include dim lines e reg op in
theorem lift_marked (inj : ∀ i, Function.Injective (FrameInputs.frame (FrameMap.forget z) i)) :
    LiftsAt (Atlas.incidence α β (Model.inputRanks α β a)) (markedPoint z inj dim lines) := by
  refine lift_of_injective z dim lines e reg op inj (scheme α β a) _ ?_ ?_
  · rw [source_marked]
    rfl
  · intro i
    rw [source_marked]
    rfl

/-- The actual scheme projection has a point satisfying the full
nilpotent lifting test at a field-valued center. -/
theorem exists_lifting_point (K α β : Type u) [Field K] [Infinite K]
    [Fintype α] [Fintype β] {ι : Type u} [Fintype ι] (a : ι → ℕ)
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β) :
    ∃ x : Spec ↧K ⟶ (scheme α β a).X,
      LiftsAt (Atlas.incidence α β (Model.inputRanks α β a)) x := by
  obtain ⟨z,hv,ht,inj,hd⟩ := exists_transverse K α β a hk hm cap total
  obtain ⟨e⟩ := Augmented.exists_equiv a cap total
  have dim : 0 < Fintype.card α + Fintype.card β := by omega
  exact ⟨_,lift_marked z dim (lines_at z hv ht) e hd.injective (open_at z ht) inj⟩

end Schubert.Witness
