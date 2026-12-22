module

public import Schubert.WitnessCharts

@[expose] public section

/-! # Lifting across arbitrary nilpotent thickenings of local charts -/

noncomputable section
namespace Schubert.Witness
open AlgebraicGeometry CategoryTheory FrameMap GrassIncidence Descent Global Augmented

universe u

/-- The reduced test algebra can have any Krull dimension. Its augmentation
need only be local. The point x fixes the value at the closed point. -/
def LocalLiftsAt {X Y : Scheme.{u}} (f : X ⟶ Y) {K : Type u} [Field K]
    (x : Spec ↧K ⟶ X) : Prop :=
  ∀ (R A : Type u) [CommRing R] [CommRing A] [Algebra K R] [Algebra K A]
    (κ : A →ₐ[K] K), (∀ t, κ t ≠ 0 → IsUnit t) →
    ∀ φ : R →ₐ[K] A, Function.Surjective φ → IsNilpotent (RingHom.ker φ.toRingHom) →
      ∀ u : Spec ↧A ⟶ X, Spec.map (CommRingCat.ofHom κ.toRingHom) ≫ u = x →
      ∀ y : Spec ↧R ⟶ Y, Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ y = u ≫ f →
        ∃! w : Spec ↧R ⟶ X, Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ w = u ∧ w ≫ f = y

section
variable {α β ι K R A : Type u} [Field K] [CommRing R] [CommRing A] [Algebra K R] [Algebra K A]
  [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
  (z : SFrame K α β a) (e : (ι × β) ≃ Out α β ι a)
  (reg : Function.Injective (differential z))
  {γ : ι → Type u} [∀ i, Fintype (γ i)]
  (s : Splittings K α β (fun i => Fintype.card β - a i) γ)
  (norm : Normalized s (FrameMap.forget z)) (op : OpenTail z.1.1 (FrameMap.forget z))
  (κ : A →ₐ[K] K) (hκ : ∀ t, κ t ≠ 0 → IsUnit t)
  (φ : R →ₐ[K] A) (onto : Function.Surjective φ) (nil : IsNilpotent (RingHom.ker φ.toRingHom))

include hκ onto nil in
theorem units_comp (r : R) (h : (κ.comp φ) r ≠ 0) : IsUnit r :=
  unit_of_reduction φ.toRingHom onto nil (hκ _ h)

include hκ reg in
theorem raw_at_lift [DecidableEq ι] [DecidableEq β] (u : BasedSource s z κ) :
    IsUnit (raw e u.val.2.1 u.val.2.2.2).det := by
  apply hκ
  rw [κ.map_det]
  have eq : (raw e u.val.2.1 u.val.2.2.2).map κ.toRingHom =
      raw e (sourceMap κ.toRingHom u.val).2.1 (sourceMap κ.toRingHom u.val).2.2.2 := by
    ext ⟨i,b⟩ j
    simp only [raw, Matrix.map_apply, Matrix.of_apply]
    rcases e j with ⟨t,r⟩ | ⟨l,h⟩
    · by_cases h : b = r <;> simp [h,sourceMap]
    · by_cases h' : i = l <;> simp [h',sourceMap]
  change (Matrix.map _ κ.toRingHom).det ≠ 0
  rw [eq,u.property.1]
  exact (unit_raw z e reg).ne_zero

include e hκ reg onto nil norm in
theorem chart_lift
    (u : BasedSource s z κ) (F : BasedTarget s z (κ.comp φ))
    (same : targetMap φ.toRingHom F.val = FrameMap.forget u.val) :
    ∃! w : BasedSource s z (κ.comp φ),
      changeSource z s (κ.comp φ) κ φ norm (units_comp κ hκ φ onto nil) (fun _ => rfl) w = u ∧
      output s z (κ.comp φ) w = F := by
  classical
  obtain ⟨v,⟨hv,hf⟩,uniq⟩ :=
    frame_lift φ.toRingHom e onto nil F.val u.val same (raw_at_lift z e reg s κ hκ u)
  have red : sourceMap (κ.comp φ).toRingHom v = z := by
    rw [← u.property.1, ← hv]
    rfl
  let w : BasedSource s z (κ.comp φ) := ⟨v,red,by rw [hf]; exact F.property.2⟩
  refine ⟨w,⟨Subtype.ext hv,Subtype.ext hf⟩,?_⟩
  rintro t ⟨hu,ht⟩
  exact Subtype.ext (uniq t.val ⟨congrArg Subtype.val hu, congrArg Subtype.val ht⟩)

variable (dim : 0 < Fintype.card α + Fintype.card β) (lines : Model.LinePoint z)

include e reg norm op dim lines in
theorem local_lift_of_chart (D : Model α β (fun i => Fintype.card (γ i)))
    (x : Spec ↧K ⟶ D.X)
    (hx : (D.source _ x).2.1 = H z.1.1)
    (hy : ∀ i, ((D.source _ x).1 i).toSubmodule = LinearMap.range (frameLin (FrameMap.forget z) i)) :
    LocalLiftsAt D.proj x := by
  intro R A _ _ _ _ κ hκ φ onto nil u hu y h
  let ρ := κ.comp φ
  have hρ := units_comp κ hκ φ onto nil
  have comp (T : Scheme) (t : Spec ↧R ⟶ T) :
      Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ t =
        Spec.map (CommRingCat.ofHom κ.toRingHom) ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ t := by
    rw [← Spec.map_comp_assoc]
    rfl
  have hy₀ : Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ y = x ≫ D.proj := by
    rw [comp,h,← Category.assoc,hu]
  let U : Model.BasedSource z κ D := ⟨u,(same_marked_point z dim lines D x hx hy κ u).mp hu⟩
  let Y : Model.BasedTarget z ρ D := ⟨y,(same_target_point z D x hy ρ y).mp hy₀⟩
  obtain ⟨v,hv⟩ := (sourceChart z s D κ dim lines norm op hκ).surjective U
  obtain ⟨F,hF⟩ := (targetChart z s D ρ norm hρ).surjective Y
  have same : targetMap φ.toRingHom F.val = FrameMap.forget v.val := by
    have w := target_chart_map z s norm D ρ hρ κ hκ φ (fun _ => rfl) F
    rw [hF,show Y.val = y from rfl,h,← show _ = u from congrArg Subtype.val hv,
      chart_square] at w
    exact congrArg Subtype.val ((targetChart z s D κ norm hκ).injective (Subtype.ext w.symm))
  obtain ⟨w,⟨hw,ho⟩,uniq⟩ := chart_lift z e reg s norm κ hκ φ onto nil v F same
  refine ⟨(sourceChart z s D ρ dim lines norm op hρ w).val,⟨?_,?_⟩,?_⟩
  · rw [source_chart_map z dim lines s norm op D ρ hρ κ hκ φ (fun _ => rfl),hw,hv]
  · rw [chart_square,ho,hF]
  · rintro t ⟨ht,ht'⟩
    have ht₀ : Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ t = x := by rw [comp,ht,hu]
    let T : Model.BasedSource z ρ D := ⟨t,(same_marked_point z dim lines D x hx hy ρ t).mp ht₀⟩
    obtain ⟨r,hr⟩ := (sourceChart z s D ρ dim lines norm op hρ).surjective T
    have e₁ := source_chart_map z dim lines s norm op D ρ hρ κ hκ φ (fun _ => rfl) r
    have e₂ := chart_square z dim lines s norm op D ρ hρ r
    rw [hr,show T.val = t from rfl,ht,← show _ = u from congrArg Subtype.val hv] at e₁
    rw [hr,show T.val = t from rfl,ht',← show _ = y from congrArg Subtype.val hF] at e₂
    have eq := uniq r ⟨(sourceChart z s D κ dim lines norm op hκ).injective (Subtype.ext e₁.symm),
      (targetChart z s D ρ norm hρ).injective (Subtype.ext e₂.symm)⟩
    rw [← eq,hr]

end

section
variable {α β ι K : Type u} [Field K] [Fintype α] [Fintype β] [Fintype ι]
    {a : ι → ℕ} (z : SFrame K α β a) (dim : 0 < Fintype.card α + Fintype.card β)
    (lines : Model.LinePoint z) (e : (ι × β) ≃ Augmented.Out α β ι a)
    (reg : Function.Injective (differential z)) (op : OpenTail z.1.1 (FrameMap.forget z))

include dim lines e reg op in
theorem local_lift_of_injective (inj : ∀ i, Function.Injective (frameLin (FrameMap.forget z) i))
    (D : Model α β (Model.inputRanks α β a)) (x : Spec ↧K ⟶ D.X)
    (hx : (D.source _ x).2.1 = H z.1.1)
    (hy : ∀ i, ((D.source _ x).1 i).toSubmodule = LinearMap.range (frameLin (FrameMap.forget z) i)) :
    LocalLiftsAt D.proj x := by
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
  exact local_lift_of_chart z e reg s norm op dim lines

include dim lines e reg op in
theorem local_lift_marked (inj : ∀ i, Function.Injective (FrameInputs.frame (FrameMap.forget z) i)) :
    LocalLiftsAt (Atlas.incidence α β (Model.inputRanks α β a)) (markedPoint z inj dim lines) := by
  refine local_lift_of_injective z dim lines e reg op inj (scheme α β a) _ ?_ ?_
  · rw [source_marked]
    rfl
  · intro i
    rw [source_marked]
    rfl

/-- The actual scheme projection has a point satisfying the full
lifting test centered at an augmented local algebra. -/
theorem exists_local_lifting_point (K α β : Type u) [Field K] [Infinite K]
    [Fintype α] [Fintype β] {ι : Type u} [Fintype ι] (a : ι → ℕ)
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β) :
    ∃ x : Spec ↧K ⟶ (scheme α β a).X,
      LocalLiftsAt (Atlas.incidence α β (Model.inputRanks α β a)) x := by
  obtain ⟨z,hv,ht,inj,hd⟩ := exists_transverse K α β a hk hm cap total
  obtain ⟨e⟩ := Augmented.exists_equiv a cap total
  have dim : 0 < Fintype.card α + Fintype.card β := by omega
  exact ⟨_,local_lift_marked z dim (lines_at z hv ht) e hd.injective (open_at z ht) inj⟩

end

end Schubert.Witness
