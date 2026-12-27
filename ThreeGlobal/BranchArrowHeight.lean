module

public import ThreeGlobal.BranchArrowRectangle
public import ThreeGlobal.ExchangeOrbitField

/-!
# Dependent mixed corners at a height-one specialization

A tuple of N parameters recovers N base coordinates polynomially.
If the base has transcendence defect one in the residue field, every
algebraically dependent lift of those parameters has precisely the
residue kernel, and the residue parameters are algebraic over the base.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

namespace Branch
open MvPolynomial ThreePlane.Cover

variable {K L R I J : Type} [Field K] [Field L] [CommRing R] [Algebra K L] [Algebra K R]
    [Finite I] [Finite J]

theorem height_parameters (a : I → MvPolynomial J K) (t : J → L)
    (card : Nat.card J = Nat.card I)
    (ht : (entryIdeal K (aeval t ∘ a)).height = 1) (hn : ¬AlgebraicIndependent K t) :
    (entryIdeal K t).height ≤ 1 ∧
    ∀ k, IsAlgebraic (Algebra.adjoin K (Set.range (aeval t ∘ a))) (t k) := by
  let x := aeval t ∘ a
  let d := (Algebra.trdeg K (IntermediateField.adjoin K (Set.range x))).toNat
  obtain ⟨u, hu⟩ := entries_independent_selection K x
  have hc : Nat.card J = d + 1 := card.trans (entryIdeal_height_eq_one_iff.mp ht)
  let E := IntermediateField.adjoin K (Set.range t)
  have hm (i) : x i ∈ E := by
    apply IntermediateField.algebra_adjoin_le_adjoin
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨a i, rfl⟩
  constructor
  · let z : Fin d → E := fun i => ⟨x (u i), hm _⟩
    have h : AlgebraicIndependent K z := AlgebraicIndependent.of_comp E.val hu
    have hl := Cardinal.toNat_le_toNat h.cardinalMk_le_trdeg (entries_trdeg_finite K t)
    rw [Cardinal.toNat_mk, Nat.card_fin] at hl
    exact entryIdeal_height_le_one_iff.mpr (hc.le.trans (Nat.add_le_add_right hl 1))
  intro k
  let S := Algebra.adjoin K (Set.range (x ∘ u))
  let T := Algebra.adjoin K (Set.range x)
  have le : S ≤ T := Algebra.adjoin_mono (Set.range_comp_subset_range _ _)
  let : Algebra S T := (Subalgebra.inclusion le).toRingHom.toAlgebra
  have : IsScalarTower S T L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  apply IsAlgebraic.extendScalars (R := S) (S := T) (Subalgebra.inclusion_injective le)
  by_contra h
  apply hn
  have hi := (hu.option_iff_transcendental (t k)).mpr h
  refine (square_parameters hi ?_ ?_).1
  · rw [hc, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
  rintro (_ | i)
  · exact IntermediateField.subset_adjoin K _ ⟨k, rfl⟩
  exact hm _

variable [IsDomain R]

theorem same_kernel (ρ : R →ₐ[K] L) (t : J → L)
    (h : (entryIdeal K t).height ≤ 1) (c : J → R)
    (hc : ρ ∘ c = t) (hn : ¬AlgebraicIndependent K c) :
    ∀ p : MvPolynomial J K, aeval t p = 0 → aeval c p = 0 := by
  let P := (aeval (R := K) c).ker
  have hn' : P ≠ ⊥ := mt algebraicIndependent_iff_ker_eq_bot.mpr hn
  have hi : P.IsPrime := RingHom.ker_isPrime _
  have le : P ≤ entryIdeal K t := by
    intro p hp
    change aeval t p = 0
    rw [← hc]
    exact (DFunLike.congr_fun (comp_aeval c ρ).symm p).trans
      ((congrArg ρ (show aeval c p = 0 from hp)).trans (map_zero ρ))
  have eq : entryIdeal K t ≤ P := by
    by_contra he
    have lo := trdeg_add_two_le_of_intermediate_prime hn' (lt_of_le_not_ge le he)
    have up := entries_trdeg_bound_of_height_le_one h
    omega
  exact fun _ hp => eq hp

theorem three_lifts_of_dependent [IsLocalRing R] [CharZero K]
    (ρ : R →ₐ[K] L) [IsLocalHom ρ] (y : Fin 3 → J → R)
    (t : J → L) (ht : ∀ i, ρ ∘ y i = t)
    (a : I → MvPolynomial J K) (card : Nat.card J = Nat.card I)
    (he : ∀ i j k, aeval (y i) (a k) = aeval (y j) (a k))
    (hx : (entryIdeal K (aeval t ∘ a)).height = 1)
    (c : Fin 3 → Fin 3 → J → R)
    (hc : ∀ i j k, (c i j k = y i k ∧ c j i k = y j k) ∨ (c i j k = y j k ∧ c j i k = y i k))
    (hd : ∀ i j, i ≠ j → ¬AlgebraicIndependent K (c i j)) :
    ∀ i j, y i = y j := by
  have hm (i j) : ρ ∘ c i j = t := by
    funext k
    rcases hc i j k with h | h
    · exact (congrArg ρ h.1).trans (congrFun (ht i) k)
    exact (congrArg ρ h.1).trans (congrFun (ht j) k)
  have hn : ¬AlgebraicIndependent K t := by
    intro hi
    rw [← hm 0 1] at hi
    exact hd 0 1 (by decide) (AlgebraicIndependent.of_comp ρ hi)
  obtain ⟨h, ha⟩ := height_parameters a t card hx hn
  exact three_lifts ρ y t ht a he ha c hc
    (fun i j hij => same_kernel ρ t h _ (hm i j) (hd i j hij))

end Branch

end ThreePlane.Exchange
