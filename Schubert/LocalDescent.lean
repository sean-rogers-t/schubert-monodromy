module

public import Schubert.SliceOrder
public import Schubert.LocalPull

@[expose] public section

/-! # Local ramification on the unmarked chart

These rings use all the equations of the normalization ideal. No
reduction or passage to a set of geometric points occurs here.
-/

noncomputable section
namespace Schubert.Descent
open Jet FrameMap GrassIncidence MvPolynomial Augmented Module

variable {k K α β ι : Type*} [Field k] [Field K] [Algebra k K] [Fintype α] [Fintype β]
  [Fintype ι] {γ : ι → Type*} {a : ι → ℕ}
  (s : Splittings K α β (fun i => Fintype.card β - a i) γ) (z : SFrame K α β a)
  [DecidableEq (TgtIdx α β a)]

abbrev sourceLocal :=
  LocalRingAt (evalK (entries z)).toRingHom (sourceI s z) (sourceI_le s z)

abbrev targetLocal :=
  LocalRingAt (evalK (values z)).toRingHom (targetI s z) (targetI_le s z)

def pullback : targetLocal s z →+* sourceLocal s z :=
  localPull _ _ (targetI_le s z) _ _ (sourceI_le s z)
    (aeval (polynomials K α β a) : Tgt K α β a →ₐ[K] Src K α β a).toRingHom
    (fun p => eval_pullback z p) (slice_pull s z).le

instance pullback_isLocalHom : IsLocalHom (pullback s z) := by
  exact localPull_isLocalHom _ _ (targetI_le s z) _ _ (sourceI_le s z)
    (aeval (polynomials K α β a) : Tgt K α β a →ₐ[K] Src K α β a).toRingHom
    (fun p => eval_pullback z p) (slice_pull s z).le

@[simp] theorem pullback_apply (b : Tgt K α β a) :
    pullback s z (localMap _ _ (targetI_le s z) b) =
      localMap _ _ (sourceI_le s z) (aeval (polynomials K α β a) b) :=
  localPull_apply _ _ (targetI_le s z) _ _ (sourceI_le s z)
    (aeval (polynomials K α β a) : Tgt K α β a →ₐ[K] Src K α β a).toRingHom
    (fun p => eval_pullback z p) (slice_pull s z).le b

/-- Both parameters have nonzero cotangent class and the pullback
is a unit times the square. It has exact order two for both the
principal ideal and maximal ideal filtrations. -/
def Ramification : Prop :=
  ∃ (f : sourceLocal s z) (b : targetLocal s z) (u : sourceLocal s z),
    f ∈ IsLocalRing.maximalIdeal (sourceLocal s z) ∧
    f ∉ IsLocalRing.maximalIdeal (sourceLocal s z) ^ 2 ∧
    b ∈ IsLocalRing.maximalIdeal (targetLocal s z) ∧
    b ∉ IsLocalRing.maximalIdeal (targetLocal s z) ^ 2 ∧
    IsUnit u ∧ pullback s z b = f ^ 2 * u ∧ (¬ f ^ 3 ∣ pullback s z b) ∧
    pullback s z b ∈ IsLocalRing.maximalIdeal (sourceLocal s z) ^ 2 ∧
    pullback s z b ∉ IsLocalRing.maximalIdeal (sourceLocal s z) ^ 3

variable [DecidableEq α] [DecidableEq β] [DecidableEq ι] [CharZero K]
  {e : (ι × β) ≃ Out α β ι a} {z : SFrame K α β a}

theorem local_index (h : Survives k e z) (norm : Normalized s (forget z)) :
    Ramification s z := by
  obtain ⟨f,b,u,⟨hf,df⟩,⟨hb,db⟩,hu,eq,ct,third⟩ := sliced_order s h norm
  obtain ⟨unit,_,cube⟩ := local_order _ _ (sourceI_le s z) f u hu ct
  refine ⟨localMap _ _ (sourceI_le s z) f, localMap _ _ (targetI_le s z) b,
    localMap _ _ (sourceI_le s z) u, (local_mem_maximal_iff _ _ _ _).mpr hf,
    local_first _ _ _ _ df, (local_mem_maximal_iff _ _ _ _).mpr hb,
    local_first _ _ _ _ db,unit,?_⟩
  rw [pullback_apply,eq]
  refine ⟨by rw [map_mul,map_pow],cube,?_,?_⟩
  · rw [map_mul,map_pow]
    apply Ideal.mul_mem_right
    exact Ideal.pow_mem_pow ((local_mem_maximal_iff _ _ _ _).mpr hf) _
  · rw [← local_map_ker _ _ (sourceI_le s z), ← Ideal.map_pow, local_mem_iff]
    rintro ⟨r,hr,hr'⟩
    exact third r hr hr'

/-- The chart exists at every surviving framed divisor point. -/
theorem exists_ramified_chart (h : Survives k e z) :
    ∃ s : Splittings K α β (fun i => Fintype.card β - a i)
      (Co K α β (fun i => Fintype.card β - a i)),
      Normalized s (forget z) ∧ OpenTail z.1.1 (forget z) ∧ Ramification s z := by
  obtain ⟨s,n,t⟩ := has_chart h
  exact ⟨s,n,t,local_index s h n⟩

end Schubert.Descent
