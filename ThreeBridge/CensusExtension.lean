module

public import ThreeBridge.Census

/-!
# Points and tangents under extension of an algebraically closed field

For a finite algebra, equality between dimension and the number of points
forces all first derivatives to vanish. Extension from an algebraically
closed field preserves both numbers and therefore the branching test.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Cover

open Module LocalLength

variable {L B : Type*} [Field L] [CommRing B] [Algebra L B] [Module.Finite L B]

/-- The scalar evaluation map onto the product over all rational points. -/
theorem evaluation_surjective :
    Function.Surjective (AlgHom.pi (fun π : B →ₐ[L] L => π)) := by
  have hpair : Pairwise (Function.onFun IsCoprime (fun π : B →ₐ[L] L => augIdeal π)) :=
    fun _ _ hne => Ideal.isCoprime_of_isMaximal (augIdeal_injective.ne hne)
  intro y
  obtain ⟨x,hx⟩ := Ideal.pi_quotient_surjective hpair
    (fun π => Ideal.Quotient.mk (augIdeal π) (algebraMap L B (y π)))
  refine ⟨x, funext fun π => ?_⟩
  have hz : π (x - algebraMap L B (y π)) = 0 := Ideal.Quotient.eq.mp (hx π)
  rw [map_sub, π.commutes, sub_eq_zero] at hz
  exact hz

/-- When the numbers agree, evaluation is injective. The indicator of
each point then annihilates its augmentation ideal. -/
theorem no_first_of_card_eq_finrank (he : Nat.card (B →ₐ[L] L) = finrank L B) :
    ∀ π : B →ₐ[L] L, ∀ f, First π f → f = 0 := by
  classical
  let := Fintype.ofFinite (B →ₐ[L] L)
  let e := AlgHom.pi (fun π : B →ₐ[L] L => π)
  have hh : finrank L B = finrank L ((B →ₐ[L] L) → L) := by
    rw [finrank_pi, ← he, Nat.card_eq_fintype_card]
  have hi : Function.Injective e :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := e.toLinearMap) hh).mpr
      evaluation_surjective
  intro π f hf
  obtain ⟨t,ht⟩ := evaluation_surjective (B := B) (L := L) (Pi.single π 1)
  have ht' : π t = 1 := (congrFun ht π).trans (Pi.single_eq_same _ _)
  apply LinearMap.ext
  intro x
  have hx : π (center π x) = 0 := center_mem π x
  have hz : t * center π x = 0 := by
    apply hi
    apply funext
    intro τ
    change τ (t * center π x) = τ 0
    rw [map_mul, map_zero]
    by_cases hτ : τ = π
    · rw [hτ, hx, mul_zero]
    rw [(show τ t = 0 from (congrFun ht τ).trans (Pi.single_eq_of_ne hτ _)), zero_mul]
  have hu := hf t (center π x)
  rw [hz, map_zero, ht', hx, hf.center_eq, mul_zero, one_mul, add_zero] at hu
  exact hu.symm

variable (L B) (E : Type*) [Field E] [Algebra L E] [IsAlgClosed L]

/-- Every extension-valued point of a finite algebra over an algebraically
closed field factors uniquely through the base field. -/
def pointsExtension : (B →ₐ[L] L) ≃ (B →ₐ[L] E) := by
  refine Equiv.ofBijective (fun π => (Algebra.ofId L E).comp π) ⟨?_, ?_⟩
  · intro π τ he
    exact AlgHom.ext fun x => (algebraMap L E).injective (AlgHom.congr_fun he x)
  intro φ
  have : Module.Finite L φ.range :=
    Module.Finite.of_surjective φ.rangeRestrict.toLinearMap φ.rangeRestrict_surjective
  let e : L ≃ₐ[L] φ.range := AlgEquiv.ofBijective (Algebra.ofId L _)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨e.symm.toAlgHom.comp φ.rangeRestrict, AlgHom.ext fun x => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (φ.rangeRestrict x))

end ThreePlane.Cover

namespace ThreePlane.Bridge

open Cover ThreePlane.Trait Module AlgebraicGeometry CategoryTheory
open scoped TensorProduct

variable {R S L E ι : Type} [CommRing R] [CommRing S] [Field L] [Field E]
    [IsAlgClosed L] {k n m : ℕ} {M : ArrayRows ι k n R} {y : Spec ↧L ⟶ Spec ↧R}

theorem FiberAlgebra.not_branch_iff {B : Type} [CommRing B] [Algebra L B] [Module.Finite L B]
    (T : FiberAlgebra M m y B) :
    ¬ Branch (projection M m) y ↔ Nat.card (B →ₐ[L] L) = finrank L B := by
  constructor
  · exact fun h => ordinary_card_eq_finrank (T.no_first h)
  intro he hb
  apply hb
  intro u v
  obtain ⟨u,rfl⟩ := (T.lifts (DualNumber L)).surjective u
  obtain ⟨v,rfl⟩ := (T.lifts (DualNumber L)).surjective v
  intro h
  rw [← T.naturality, ← T.naturality] at h
  exact congrArg (T.lifts (DualNumber L))
    (no_tangent_injective (no_first_of_card_eq_finrank he) ((T.lifts L).injective h))

variable {b : Spec ↧R} [Algebra (Ring b) S] [Module.Finite (Ring b) S]
   [Algebra (Ring b) L] [Algebra (Ring b) E] [Algebra L E] [IsScalarTower (Ring b) L E]

def pointsTower (b : Spec ↧R) (S L E : Type) [CommRing S] [Field L] [Field E]
    [IsAlgClosed L] [Algebra (Ring b) S] [Module.Finite (Ring b) S]
    [Algebra (Ring b) L] [Algebra (Ring b) E] [Algebra L E] [IsScalarTower (Ring b) L E] :
    (S →ₐ[Ring b] L) ≃ (S →ₐ[Ring b] E) :=
  ((AlgHom.liftEquiv (Ring b) L S L).trans (pointsExtension L _ E)).trans
    (AlgHom.liftEquiv (Ring b) L S E).symm

theorem points_tower (b : Spec ↧R) (S L E : Type) [CommRing S] [Field L] [Field E]
    [IsAlgClosed L] [Algebra (Ring b) S] [Module.Finite (Ring b) S]
    [Algebra (Ring b) L] [Algebra (Ring b) E] [Algebra L E] [IsScalarTower (Ring b) L E] :
    Nat.card (S →ₐ[Ring b] L) = Nat.card (S →ₐ[Ring b] E) :=
  Nat.card_congr (pointsTower b S L E)

theorem branch_tower [IsAlgClosed E] (C : Chart (projection M m) b S) :
    Branch (projection M m) (point b L) ↔ Branch (projection M m) (point b E) := by
  have he := TensorProduct.AlgebraTensorModule.cancelBaseChange (Ring b) L E E S
  apply not_iff_not.mp
  rw [(specialAlgebra C L).not_branch_iff, (specialAlgebra C E).not_branch_iff,
    ← Nat.card_congr (AlgHom.liftEquiv (Ring b) L S L),
    ← Nat.card_congr (AlgHom.liftEquiv (Ring b) E S E), points_tower b S L E,
    ← he.finrank_eq, finrank_baseChange (S := L)]


open ThreePlane.Frame
open scoped Classical

section Criterion

variable {K F₀ : Type*} [Field K] [CharZero K] [Algebra K L] [Field F₀]
    [Fintype ι] [IsAlgClosed E] [IsLocalHom (algebraMap (Ring b) L)]
    {a : ι → Fin k → ℕ} {g : ι → Frame L (Fin n)} {g₀ : ι → Frame E (Fin n)}

omit [Algebra L E] [IsScalarTower (Ring b) L E] in
/-- Equality holds precisely for a free finite chart with unbranched
generic fiber. The generic field test need only be injective on the base. -/
theorem chart_census_iff (C : Chart (projection M m) b S)
    (inj : Function.Injective (algebraMap (Ring b) E))
    (shape : Shape a n m) (w : Positive F₀ a n m) (d : Divisorial K g) (hk : k ≤ 3)
    (hs : AtFlags M (point b L) g a m) (hg : AtFlags M (point b E) g₀ a m) :
    Nat.card ↥(solutions g₀ a m) = Nat.card ↥(solutions g a m) +
      (if Branch (projection M m) (point b L) then 1 else 0) ↔
    Module.Free (Ring b) S ∧ ¬ Branch (projection M m) (point b E) := by
  rw [← fiber_census (specialAlgebra C L) shape w d hk hs,
    ← Nat.card_congr ((specialAlgebra C E).planes hg shape.size),
    (specialAlgebra C E).not_branch_iff, ← field_length_eq_special_iff (Ring b) S L E inj]
  have ha := card_algHom_le_finrank E (E ⊗[Ring b] S) E
  have hb := field_length_le_special (Ring b) S L E
  exact ⟨fun he => ⟨le_antisymm hb (he ▸ ha), le_antisymm ha (he.symm ▸ hb)⟩,
    fun ⟨h₁,h₂⟩ => h₂.trans h₁⟩

end Criterion
end ThreePlane.Bridge
