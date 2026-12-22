module

public import Schubert.NonfiniteCodimension

@[expose] public section

/-!
# A common generic point for the base and dominance

All independent input frames over extension fields define the same
scheme point. The local family through each base point proves the
specialization assertion directly. This both identifies the generic
point and places it in the image and the maximal finite open.
-/

noncomputable section
namespace Schubert.Relative
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Global FrameMap Intrinsic
open Elimination Reindex FrameInputs MvPolynomial

universe u
variable (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]

section Tuple
variable (τ : Type u)

abbrev Rational := FractionRing (MvPolynomial τ k)

def tuple : τ → Rational k τ :=
  fun i => algebraMap (MvPolynomial τ k) (Rational k τ) (X i)

theorem independent_tuple : AlgebraicIndependent k (tuple k τ) := by
  let A := MvPolynomial τ k
  let f := IsScalarTower.toAlgHom k A (Rational k τ)
  have eq : (aeval (tuple k τ) : A →ₐ[k] Rational k τ) = f := (aeval_unique f).symm
  rw [algebraicIndependent_iff_injective_aeval, eq]
  exact IsFractionRing.injective A _

theorem factor_tuple {x : τ → K} (h : AlgebraicIndependent k x) :
    ∃ φ : Rational k τ →ₐ[k] K, ∀ i, φ (tuple k τ i) = x i := by
  refine ⟨IsFractionRing.liftAlgHom (algebraicIndependent_iff_injective_aeval.mp h),fun i => ?_⟩
  simp [tuple]

end Tuple

theorem same_field_image {L : Type u} [Field L] [Algebra k L] {Y : Scheme.{u}}
    (φ : K →ₐ[k] L) (f : Spec ↧K ⟶ Y) (g : Spec ↧L ⟶ Y)
    (eq : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ f = g) :
    f (IsLocalRing.closedPoint K) = g (IsLocalRing.closedPoint L) := by
  subst g
  exact congrArg f (Subsingleton.elim (α := PrimeSpectrum K) _ _)

variable {α β ι : Type u} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

def genericFrame (α β : Type u) [Fintype β] {ι : Type u} (a : ι → ℕ) :
    Target (Rational k (TgtIdx α β a)) α β (fun i => Fintype.card β - a i) :=
  (tEquiv (a := a)).symm (tuple k (TgtIdx α β a))

omit [Fintype α] [Fintype ι] in
theorem genericFrame_indep :
    AlgebraicIndependent k (tEquiv (a := a) (genericFrame k α β a)) := by
  rw [genericFrame,LinearEquiv.apply_symm_apply]
  exact independent_tuple _ _

def genericInput (α β : Type u) [Fintype α] [Fintype β] (a : ι → ℕ)
    (hk : 0 < Fintype.card α) : Base k α β a :=
  input k (a := a) (inputPoints (genericFrame k α β a)
    (generic_frame_injective hk _ (genericFrame_indep k)))
    (IsLocalRing.closedPoint _)

theorem genericInput_eq (hk : 0 < Fintype.card α)
    (y : Target K α β (fun i => Fintype.card β - a i)) (inj : ∀ i, Function.Injective (frame y i))
    (hy : AlgebraicIndependent k (tEquiv (a := a) y)) :
    genericInput k α β a hk =
      input k (a := a) (inputPoints y inj) (IsLocalRing.closedPoint K) := by
  obtain ⟨φ,hφ⟩ := factor_tuple k _ hy
  unfold genericInput
  apply same_field_image k φ
  rw [input_natural]
  congr 1
  apply map_inputFrame φ.toRingHom _ (genericFrame k α β a) (fun _ => rfl)
  unfold genericFrame
  rw [target_unflatten, show (fun i => φ.toRingHom (tuple k (TgtIdx α β a) i)) =
    tEquiv (a := a) y from funext hφ,LinearEquiv.symm_apply_apply]

theorem genericInput_specializes (hk : 0 < Fintype.card α) (b : Base k α β a) :
    genericInput k α β a hk ⤳ b := by
  obtain ⟨R,_,_,_,x,g,hb,hfamily,⟨E,_,_,φ,_,ind⟩,_⟩ := local_family k hk b
  obtain ⟨y,inj,e,he⟩ := hfamily E φ
  rw [genericInput_eq k hk y inj (e.symm ▸ ind),← he,← hb]
  exact (IsLocalRing.specializes_closedPoint _).map g.continuous

theorem genericInput_generic (hk : 0 < Fintype.card α) :
    IsGenericPoint (genericInput k α β a hk) Set.univ :=
  isGenericPoint_iff_specializes.mpr fun b => iff_of_true (genericInput_specializes k hk b) trivial

theorem irreducible_base (hk : 0 < Fintype.card α) : IrreducibleSpace (Base k α β a) :=
  (irreducibleSpace_def _).mpr (genericInput_generic k hk).isIrreducible

end Schubert.Relative
