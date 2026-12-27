module

public import ThreeGlobal.RealizeLift

/-!
# Quadratic class separation by permutation of solutions

A lift of every shear permuting the solution set suffices. It need
not preserve any chosen labels or generators of field extensions.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open Equiv MvPolynomial IsFractionRing Wreath

variable {K F U L : Type} [Field K] [Field L] [Field F] [Algebra F L]

def genericMap (R F L : Type) [CommRing R] [Field F] [Field L] [Algebra R F] [Algebra F L] :=
  (algebraMap F L).comp (algebraMap R F)

theorem genericMap_inj (R F L : Type) [CommRing R] [IsDomain R] [Field F] [Field L]
    [Algebra R F] [IsFractionRing R F] [Algebra F L] :
    Function.Injective (genericMap R F L) :=
  (algebraMap F L).injective.comp (IsFractionRing.injective R F)

theorem invariant_of_lift [Fintype U] [Algebra (MvPolynomial U K) F]
    [IsFractionRing (MvPolynomial U K) F] {T : (U → K) →ₗ[K] (U → K)} {x : F}
    (fixed : ∀ t, ∃ τ, Lift (genericMap (MvPolynomial U K) F L) T t τ ∧
      τ (algebraMap F L x) = algebraMap F L x) :
    RationalLine (num (MvPolynomial U K) x) (den (MvPolynomial U K) x).val T := by
  let R := MvPolynomial U K
  let P := num R x
  let Q := (den R x).val
  let w := genericMap R F L
  have eq : w P = algebraMap F L x * w Q := by
    have e := (div_eq_iff (denominator_ne (R := R) x)).mp (mk'_num_den' R x)
    change algebraMap F L (algebraMap R F P) = _ * algebraMap F L (algebraMap R F Q)
    rw [← map_mul]
    exact congrArg (algebraMap F L) e
  intro y t
  obtain ⟨τ,hτ,hx⟩ := fixed t
  obtain ⟨P',hp⟩ := polynomial_linear (LinearMap.id + t • T) P
  obtain ⟨Q',hq⟩ := polynomial_linear (LinearMap.id + t • T) Q
  have eq' : w P' = algebraMap F L x * w Q' := by
    rw [← hτ P P' hp,← hτ Q Q' hq]
    change τ (w P) = _ * τ (w Q)
    rw [eq,map_mul,hx]
  have cross : P' * Q = Q' * P := by
    apply genericMap_inj R F L
    change w _ = w _
    rw [map_mul,map_mul,eq',eq]
    ac_rfl
  have r := congrArg (eval y) cross
  rw [map_mul,map_mul,hp,hq] at r
  exact r

variable {ι κ P I Y J : Type} [Group P] [Fintype I] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [IsAlgClosed K] [CharZero K] [Infinite K] [CharZero L]
  [IsGalois F L] {d : ℕ} [Algebra (ParameterRing K ι κ d) F]
  [IsFractionRing (ParameterRing K ι κ d) F]
  {A S : I → ι → Submodule K (Vector K d)} {α : P →* Perm Y}
  {f : I → (L ≃ₐ[F] L) →* P} {obs : I → Y → J → L}

/-- A shear preserving the flag projections permutes the solutions in
one fiber. This suffices for an independent product. -/
theorem independent_of_reads (full : Full α) (faith : Function.Injective α)
    (onto : ∀ i, Function.Surjective (f i)) (small : Fintype.card κ < d)
    (apart : ∀ i j, i ≠ j → ∀ k, ¬ A j k ≤ S i k)
    (sep : ∀ i, Function.Injective (obs i))
    (move : ∀ i g, Reads (obs i) g.toRingEquiv (α (f i g)))
    (stable : ∀ i k (v : Vector K d) (φ : Vector K d →ₗ[K] K), φ v = 0 →
      (S i k ≤ φ.ker ∨ v ∈ A i k) → ∀ t, ∃ τ r,
        Lift (genericMap (ParameterRing K ι κ d) F L) (shear κ k v φ) t τ ∧
        Reads (obs i) τ r) : Function.Surjective (tuple f) := by
  have : Finite Y := full.finite
  have : Finite P := Finite.of_injective α faith
  refine independent_product (u := MonoidHom.id (L ≃ₐ[F] L)) full faith onto
    (fun z h => IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed z).mpr h))
    small apart ?_
  intro i χ
  obtain ⟨x,hx,hf⟩ := radical_read faith (sep i) (move i) χ
  refine ⟨x,hx,fun k v φ hz ha => invariant_of_lift (L := L) (fun t => ?_)⟩
  obtain ⟨τ,hτ,hr⟩ := lift_fixing (shear_nil k v φ hz) (stable i k v φ hz ha) t
  exact ⟨τ,hτ,hf τ hr⟩

end ThreePlane.Exchange.Realize
