module

public import Schubert.RelativeProblem

@[expose] public section

/-!
# Finiteness in codimension one on the product of Grassmannians

At an arbitrary base point choose an arbitrary input frame over its residue
field. A family over the local ring of that frame meets the finite open
at all evaluations with at most one equation. A local function from the
base separates its generic and special image. Cutting by a prime factor
of the pulled-back function produces a strict intermediate point.
-/

noncomputable section
namespace Schubert.Relative
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Global FrameMap Intrinsic
open Elimination Reindex FrameInputs

universe u

variable (k : Type u) [Field k] {α β ι : Type u}
    [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

variable {R K : Type u} [CommRing R] [Field K] [Algebra k R] [Algebra k K]

theorem closed_of_reflect [IsLocalRing R] (ρ : R →ₐ[k] K)
    (hu : ∀ r, ρ r ≠ 0 → IsUnit r) :
    Spec.map (CommRingCat.ofHom ρ.toRingHom) (IsLocalRing.closedPoint K) =
      (IsLocalRing.closedPoint R : PrimeSpectrum R) := by
  apply PrimeSpectrum.ext
  ext r
  change ¬ IsUnit (ρ r) ↔ ¬ IsUnit r
  exact not_congr ⟨fun h => hu r h.ne_zero, fun h => h.map ρ⟩

omit [Fintype α] [Fintype ι] in
theorem target_unflatten (φ : R →+* K) (x : TgtIdx α β a → R) :
    targetMap φ ((tEquiv (a := a)).symm x) =
      (tEquiv (a := a)).symm (fun i => φ (x i)) := by
  apply (tEquiv (a := a)).injective
  rw [Descent.tEquiv_targetMap,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

/-- A frame lift in the ambient polynomial local ring, without a generic
choice of basis in the special fiber. -/
theorem local_family (hk : 0 < Fintype.card α) (b : Base k α β a) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsLocalRing R) (_ : Algebra k R)
      (x : TgtIdx α β a → R) (g : Spec ↧R ⟶ Base k α β a),
      g (IsLocalRing.closedPoint R) = b ∧
      (∀ (E : Type u) [Field E] [Algebra k E] (φ : R →ₐ[k] E),
        ∃ (y : Target E α β (fun i => Fintype.card β - a i))
          (inj : ∀ i, Function.Injective (frame y i)),
          tEquiv (a := a) y = (fun i => φ (x i)) ∧
          Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ g = input k (a := a) (inputPoints y inj)) ∧
      (∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (φ : R →ₐ[k] E),
        Function.Injective φ ∧ AlgebraicIndependent k (fun i => φ (x i))) ∧
      ∀ r, ¬ IsUnit r → ∃ (E : Type u) (_ : Field E) (_ : Algebra k E)
        (φ : R →ₐ[k] E), φ r = 0 ∧ Principal k (fun i => φ (x i)) := by
  obtain ⟨L,_,_,B,hB⟩ := fields_cover k b
  obtain ⟨y,inj,hy⟩ := exists_inputFrames hk B
  obtain ⟨A,_,_,_,x,ρ,hx,hu,hgen,hcut⟩ := local_axes k (tEquiv (a := a) y)
  let F := (tEquiv (a := a)).symm x
  have eq : targetMap ρ.toRingHom F = y := by
    unfold F
    rw [target_unflatten, show (fun i => ρ.toRingHom (x i)) =
      tEquiv (a := a) y from funext hx, LinearEquiv.symm_apply_apply]
  obtain ⟨D,hD⟩ := frame_family.{u} hk ρ.toRingHom hu F (eq.symm ▸ inj)
  refine ⟨A,inferInstance,inferInstance,inferInstance,x,input k (a := a) D,?_,?_,hgen,hcut⟩
  · obtain ⟨hj,he⟩ := hD L ρ.toRingHom
    have e : mapInputs ρ.toRingHom D = B := by
      subst B
      rw [← he]
      congr 1
    rw [← closed_of_reflect k ρ hu]
    change (Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ input k (a := a) D)
      (IsLocalRing.closedPoint L) = b
    rw [input_natural,e,hB]
  · intro E _ _ φ
    obtain ⟨hj,he⟩ := hD E φ.toRingHom
    refine ⟨_,hj,?_,?_⟩
    · rw [Descent.tEquiv_targetMap,show tEquiv (a := a) F = x from
        LinearEquiv.apply_symm_apply _ _]
      rfl
    · rw [input_natural,he]

variable [CharZero k]

theorem frame_in_open
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β) (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (y : Target K α β (fun i => Fintype.card β - a i))
    (inj : ∀ i, Function.Injective (frame y i))
    (hy : Principal k (tEquiv (a := a) y)) :
    input k (a := a) (inputPoints y inj) (IsLocalRing.closedPoint K) ∈
      finiteOpen k α β a := by
  change (input k (a := a) (inputPoints y inj) ≫ down k α β a)
    (IsLocalRing.closedPoint K) ∈ (problem α β a).finiteLocus
  rw [input_down]
  exact in_finite_open hk hm cap total y inj hy

theorem nonfinite_codimension
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β) (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (b : Base k α β a) (bad : b ∉ finiteOpen k α β a) : 2 ≤ Order.coheight b := by
  obtain ⟨A,_,_,_,x,g,hb,hfamily,hgen,hcut⟩ := local_family k hk b
  subst b
  refine ThreePoints.coheight_two g x _ ?_ hgen hcut bad
  intro E _ _ φ h
  obtain ⟨y,inj,e,he⟩ := hfamily E φ
  change (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ g) (IsLocalRing.closedPoint E) ∈ _
  rw [he]
  exact frame_in_open k hk hm cap total y inj (e.symm ▸ h)

end Schubert.Relative
