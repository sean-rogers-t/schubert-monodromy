module

public import Schubert.WitnessScheme
public import Schubert.WitnessNilpotent

@[expose] public section

/-! # Unique nilpotent lifting descends through the normalized graph charts -/

noncomputable section
namespace Schubert.Witness
open Matrix FrameMap FrameInputs GrassIncidence Descent Global Augmented

universe u
variable {α β ι K R : Type u} [Field K] [CommRing R] [Algebra K R]
  [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
  (z : SFrame K α β a) (e : (ι × β) ≃ Out α β ι a)
  (reg : Function.Injective (differential z))
  (ρ : R →ₐ[K] K) (nil : IsNilpotent (RingHom.ker ρ.toRingHom))

include reg in
theorem unit_raw [DecidableEq ι] [DecidableEq β] :
    IsUnit (raw e z.2.1 z.2.2.2).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y h
  have same : (x, (0 : Passive K α β a)) = (y, 0) := by
    apply (sourceChange e z).symm.injective
    apply reg
    apply (targetChange z).injective
    rw [differential_apply,differential_apply,differential_block,differential_block]
    exact Prod.ext h rfl
  exact congrArg Prod.fst same

include nil in
theorem detects_units (r : R) (hr : ρ r ≠ 0) : IsUnit r :=
  unit_of_reduction ρ.toRingHom (fun t => ⟨algebraMap K R t,ρ.commutes t⟩)
    nil (isUnit_iff_ne_zero.mpr hr)

variable {γ : ι → Type u} [∀ i, Fintype (γ i)]
  (s : Splittings K α β (fun i => Fintype.card β - a i) γ)
  (norm : Normalized s (forget z)) (op : OpenTail z.1.1 (forget z))

include reg nil e in
theorem output_bijective : Function.Bijective (output s z ρ) := by
  classical
  have uniq (F : BasedTarget s z ρ) :
      ∃! w : SFrame R α β a, sourceMap ρ.toRingHom w = z ∧ forget w = F.val :=
    frame_lift ρ.toRingHom e (fun t => ⟨algebraMap K R t,ρ.commutes t⟩)
      nil F.val z F.property.1 (unit_raw z e reg)
  constructor
  · intro w v h
    exact Subtype.ext ((uniq (output s z ρ v)).unique ⟨w.property.1,congrArg Subtype.val h⟩
      ⟨v.property.1,rfl⟩)
  · intro F
    obtain ⟨w, hw, hf⟩ := (uniq F).exists
    exact ⟨⟨w,hw,by rw [hf]; exact F.property.2⟩,Subtype.ext hf⟩

/-- Transfer bijectivity across a commuting square with two bijective sides. -/
private theorem across {P Q P' Q' : Type*} {f : P → Q} {g : P' → Q'}
    {u : P → P'} {v : Q → Q'} (hu : Function.Bijective u) (hv : Function.Bijective v)
    (hf : Function.Bijective f) (sq : ∀ x, g (u x) = v (f x)) : Function.Bijective g := by
  constructor
  · intro x y h
    obtain ⟨x,rfl⟩ := hu.surjective x
    obtain ⟨y,rfl⟩ := hu.surjective y
    rw [sq,sq] at h
    exact congrArg u (hf.injective (hv.injective h))
  · intro y
    obtain ⟨y,rfl⟩ := hv.surjective y
    obtain ⟨x,rfl⟩ := hf.surjective y
    exact ⟨u x,sq x⟩

include reg nil e norm op in
theorem grass_lift : Function.Bijective (forgetPlane z ρ (γ := γ)) := by
  have h := detects_units ρ nil
  have proj : Function.Bijective (projection s z ρ) :=
    across (unmark_bijective s z ρ op h) (unframe_bijective s z ρ)
      (output_bijective z e reg ρ nil s) (fun _ => rfl)
  exact across (toIncidence_bijective s z ρ norm op h) (toInputs_bijective s z ρ norm h)
    proj (fun _ => rfl)

include reg nil e norm op in
theorem based_bijective (D : Model α β (fun i => Fintype.card (γ i)))
    (dim : 0 < Fintype.card α + Fintype.card β) (lines : Model.LinePoint z) :
    Function.Bijective (Model.basedProj z ρ D) := by
  let u := Model.basedIncidence z ρ D (detects_units ρ nil) dim lines
  let v := Model.basedInputs z ρ D
  refine across u.symm.bijective v.symm.bijective
    (grass_lift z e reg ρ nil s norm op) ?_
  intro x
  apply v.injective
  rw [Equiv.apply_symm_apply]
  exact (Model.based_square z ρ D (detects_units ρ nil) dim lines (u.symm x)).trans
    (congrArg (forgetPlane z ρ) (u.apply_symm_apply x))

end Schubert.Witness
