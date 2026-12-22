module

public import Schubert.WitnessPoint

@[expose] public section

/-! # Based scheme charts with canonical moving frames

The projection and the two families of charts commute with maps between
augmented local algebras, with no nilpotence hypothesis on the maximal
ideals. In particular the smaller ring in a lifting test can itself be
a local ring of a scheme.
-/

noncomputable section
namespace Schubert.Witness
open AlgebraicGeometry CategoryTheory FrameMap GrassIncidence Descent Global

universe u
variable {α β ι K R A : Type u} [Field K] [CommRing R] [CommRing A] [Algebra K R] [Algebra K A]
  [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
  (z : SFrame K α β a) (dim : 0 < Fintype.card α + Fintype.card β)
  (lines : Model.LinePoint z)
  {γ : ι → Type u} [∀ i, Fintype (γ i)]
  (s : Splittings K α β (fun i => Fintype.card β - a i) γ)
  (norm : Normalized s (FrameMap.forget z)) (op : OpenTail z.1.1 (FrameMap.forget z))
  (D : Model α β (fun i => Fintype.card (γ i)))
  (ρ : R →ₐ[K] K) (hρ : ∀ r, ρ r ≠ 0 → IsUnit r)
  (κ : A →ₐ[K] K) (hκ : ∀ t, κ t ≠ 0 → IsUnit t)
  (φ : R →ₐ[K] A) (red : ∀ r, κ (φ r) = ρ r)

omit [Fintype ι] in
def targetChart (norm : Normalized s (FrameMap.forget z)) (hρ : ∀ r, ρ r ≠ 0 → IsUnit r) :
    BasedTarget s z ρ ≃ Model.BasedTarget z ρ D :=
  (Equiv.ofBijective _ (unframe_bijective s z ρ)).trans
    ((Equiv.ofBijective _ (toInputs_bijective s z ρ norm hρ)).trans (Model.basedInputs z ρ D).symm)

omit [Fintype ι] in
def sourceChart (dim : 0 < Fintype.card α + Fintype.card β) (lines : Model.LinePoint z)
    (norm : Normalized s (FrameMap.forget z)) (op : OpenTail z.1.1 (FrameMap.forget z))
    (hρ : ∀ r, ρ r ≠ 0 → IsUnit r) :
    BasedSource s z ρ ≃ Model.BasedSource z ρ D :=
  (Equiv.ofBijective _ (unmark_bijective s z ρ op hρ)).trans
    ((Equiv.ofBijective _ (toIncidence_bijective s z ρ norm op hρ)).trans
      (Model.basedIncidence z ρ D hρ dim lines).symm)

omit [Fintype ι] in
theorem target_chart_plane (F : BasedTarget s z ρ) (i : ι) :
    (D.target _ (targetChart z s D ρ norm hρ F).val i).toSubmodule =
      LinearMap.range (frameLin F.val i) := by
  change ((D.target ↧R) ((D.target ↧R).symm (toInputs s z ρ (unframe s z ρ F)).val) i).toSubmodule = _
  rw [Equiv.apply_symm_apply]
  change (input (extendSplittings R s) i ((unframe s z ρ F).val i)).toSubmodule = _
  rw [input_toSubmodule,unframe_y]

omit [Fintype ι] in
theorem source_chart_plane (w : BasedSource s z ρ) :
    (D.source _ (sourceChart z s D ρ dim lines norm op hρ w).val).2.1 = H w.val.1.1 := by
  let h := (Model.basedIncidence z ρ D hρ dim lines).apply_symm_apply
    (toIncidence s z ρ op hρ (unmark s z ρ w))
  exact congrArg (fun p => p.val.1) h

omit [Fintype ι] in
theorem chart_square (w : BasedSource s z ρ) :
    (sourceChart z s D ρ dim lines norm op hρ w).val ≫ D.proj =
      (targetChart z s D ρ norm hρ (output s z ρ w)).val := by
  apply (D.target _).injective
  have sq := Model.based_square z ρ D hρ dim lines (sourceChart z s D ρ dim lines norm op hρ w)
  have h := (Model.basedIncidence z ρ D hρ dim lines).apply_symm_apply
    (toIncidence s z ρ op hρ (unmark s z ρ w))
  exact congrArg Subtype.val (sq.trans ((congrArg (forgetPlane z ρ) h).trans
    ((Model.basedInputs z ρ D).apply_symm_apply (toInputs s z ρ
      (unframe s z ρ (output s z ρ w)))).symm))

include norm red hρ in
theorem normalized_change (F : BasedTarget s z ρ) :
    Normalized (extendSplittings A s) (targetMap φ.toRingHom F.val) := by
  classical
  obtain ⟨p,rfl⟩ := (readTarget_bijective s z ρ norm hρ).surjective F
  rw [← readTarget_map s z ρ κ φ red norm p]
  exact (readTarget s z κ norm _).property.2

def changeTarget (norm : Normalized s (FrameMap.forget z)) (hρ : ∀ r, ρ r ≠ 0 → IsUnit r)
    (red : ∀ r, κ (φ r) = ρ r) (F : BasedTarget s z ρ) : BasedTarget s z κ := by
  refine ⟨targetMap φ.toRingHom F.val, ?_, normalized_change z s norm ρ hρ κ φ red F⟩
  apply Eq.trans _ F.property.1
  exact Prod.ext (funext fun i => funext fun b => red _)
    (Prod.ext (funext fun i => funext fun b => red _)
      (Prod.ext (funext fun i => Matrix.ext fun _ _ => red _)
        (funext fun i => Matrix.ext fun _ _ => red _)))

def changeSource (norm : Normalized s (FrameMap.forget z)) (hρ : ∀ r, ρ r ≠ 0 → IsUnit r)
    (red : ∀ r, κ (φ r) = ρ r) (w : BasedSource s z ρ) : BasedSource s z κ := by
  refine ⟨sourceMap φ.toRingHom w.val, ?_, ?_⟩
  · apply Eq.trans _ w.property.1
    exact Prod.ext (Prod.ext (Matrix.ext fun _ _ => red _) (funext fun _ => funext fun _ => red _))
      (Prod.ext (funext fun _ => funext fun _ => red _)
        (Prod.ext (funext fun _ => Matrix.ext fun _ _ => red _)
          (funext fun _ => Matrix.ext fun _ _ => red _)))
  · rw [forget_sourceMap]
    exact normalized_change z s norm ρ hρ κ φ red (output s z ρ w)

include red in
theorem target_chart_map (F : BasedTarget s z ρ) :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (targetChart z s D ρ norm hρ F).val =
      (targetChart z s D κ norm hκ (changeTarget z s ρ κ φ norm hρ red F)).val := by
  apply (D.target _).injective
  rw [D.target_nat]
  funext i
  apply Module.Grassmannian.ext
  rw [target_chart_plane]
  change Submodule.span A (mapAmbient (α:=α) (β:=β) φ.toRingHom ''
    ((D.target _ (targetChart z s D ρ norm hρ F).val i).toSubmodule : Set _)) = _
  rw [target_chart_plane]
  exact extends_frameLin φ.toRingHom F.val i

omit [Fintype ι] in
include dim lines hκ in
theorem ext_source (t : Spec ↧A ⟶ D.X) (p : Model.BasedSource z κ D)
    (hg : (D.source _ t).2.1 = (D.source _ p.val).2.1)
    (hp : t ≫ D.proj = p.val ≫ D.proj) : t = p.val := by
  have ht : (D.source _ t).1 = (D.source _ p.val).1 := by
    simpa only [D.proj_apply,Global.project] using congrArg (D.target ↧A) hp
  let T : Model.BasedSource z κ D := ⟨t,by rw [hg,ht]; exact p.property⟩
  have eq : T = p := by
    apply (Model.basedForget_bijective z κ D hκ dim lines).injective
    exact Subtype.ext (Prod.ext hg (Subtype.ext ht))
  exact congrArg Subtype.val eq

include red in
theorem source_chart_map (w : BasedSource s z ρ) :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (sourceChart z s D ρ dim lines norm op hρ w).val =
      (sourceChart z s D κ dim lines norm op hκ (changeSource z s ρ κ φ norm hρ red w)).val := by
  apply ext_source z dim lines D κ hκ
  · rw [D.source_nat,source_chart_plane]
    change mapPlane φ.toRingHom (D.source _ (sourceChart z s D ρ dim lines norm op hρ w).val).2.1 = _
    rw [source_chart_plane]
    exact Module.Grassmannian.ext (extends_H φ.toRingHom w.val.1.1)
  · rw [Category.assoc,chart_square,chart_square,target_chart_map z s norm D ρ hρ κ hκ φ red]
    apply congrArg (fun F => (targetChart z s D κ norm hκ F).val)
    exact Subtype.ext (forget_sourceMap φ.toRingHom w.val).symm

end Schubert.Witness
