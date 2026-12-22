module

public import Schubert.WitnessChord

@[expose] public section

/-! # Formal lifting on the determinant open in arbitrary characteristic

Given a surjection with nilpotent kernel and a frame downstairs
where the augmented determinant is a unit, every lift of the input
frame has exactly one lift of the source frame reducing to the
prescribed point. This uses the mixed chord matrix, even when the
coefficient rings have zero divisors.
-/

noncomputable section
namespace Schubert.Witness
open FrameMap Augmented Matrix

variable {α β ι R A : Type*} [CommRing R] [CommRing A] [Fintype β] {a : ι → ℕ}
  (φ : R →+* A) (e : (ι × β) ≃ Out α β ι a)

theorem reduce_unpack (p : ι × β → R) :
    reduceBlock (a := a) (α := α) φ ((pack e).symm p) = (pack e).symm (φ ∘ p) := rfl

variable [Fintype α] [Fintype ι] [DecidableEq ι] [DecidableEq β]
  (onto : Function.Surjective φ) (nil : IsNilpotent (RingHom.ker φ))
  (F : TargetOf R α β a)
  (z : Source A α β (fun i => Fintype.card β - a i))
  (red : targetMap φ F = forget z) (unit : IsUnit (raw e z.2.1 z.2.2.2).det)

include onto nil red unit in
theorem block_lift :
    ∃! p : Block R α β a, reduceBlock φ p = z.1 ∧ Incident p.1 p.2 F := by
  let f := fun p => residual F ((pack e).symm p)
  let C := fun p q => chord F e ((pack e).symm p) ((pack e).symm q)
  have hd (p q) : f p - f q = C p q *ᵥ (p - q) := by
    rw [show f p - f q = _ from residual_sub F e ((pack e).symm p) ((pack e).symm q),
      map_sub, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have reduced (p : ι × β → R) (hp : φ ∘ p = pack e z.1) : φ ∘ f p = 0 := by
    dsimp only [f]
    rw [residual_map, reduce_unpack, hp, red, LinearEquiv.symm_apply_apply, residual_zero]
    exact incident_forget z
  have hc (p q : ι × β → R) (hp : φ ∘ p = pack e z.1) (hq : φ ∘ q = pack e z.1) :
      (C p q).map φ = raw e z.2.1 z.2.2.2 := by
    dsimp only [C]
    rw [chord_map, reduce_unpack, reduce_unpack, hp, hq, red,
      LinearEquiv.symm_apply_apply, chord_forget]
  obtain ⟨p,⟨hp,hf⟩,uniq⟩ :=
    chord_lift φ onto nil (pack e z.1) f C _ unit hd reduced hc
  refine ⟨(pack e).symm p, ⟨?_, (residual_zero F _).mp hf⟩, ?_⟩
  · rw [reduce_unpack,hp,LinearEquiv.symm_apply_apply]
  · rintro q ⟨hq,hi⟩
    apply (pack e).injective
    rw [LinearEquiv.apply_symm_apply]
    apply uniq
    constructor
    · apply (pack e).symm.injective
      rw [← reduce_unpack, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
      exact hq
    · dsimp only [f]
      rw [LinearEquiv.symm_apply_apply,residual_zero]
      exact hi

include onto nil red unit in
theorem frame_lift :
    ∃! w : Source R α β (fun i => Fintype.card β - a i),
      sourceMap φ w = z ∧ forget w = F := by
  obtain ⟨p,⟨hp,hi⟩,uniq⟩ := block_lift φ e onto nil F z red unit
  let u : Incidence R α β (fun i => Fintype.card β - a i) := ⟨(p,F),hi⟩
  refine ⟨incidenceEquiv.symm u, ⟨?_,forget_incidenceEquiv_symm u⟩, ?_⟩
  · apply incidenceEquiv.injective
    rw [incidenceEquiv_map, Equiv.apply_symm_apply]
    exact Subtype.ext (Prod.ext hp red)
  · rintro w ⟨hw,hf⟩
    have hq : w.1 = p := by
      apply uniq
      refine ⟨congrArg Prod.fst hw,?_⟩
      rw [← hf]
      exact incident_forget w
    apply incidenceEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (Prod.ext hq hf)

end Schubert.Witness
