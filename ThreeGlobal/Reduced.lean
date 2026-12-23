module

public import ThreeBridge

/-!
# Reducedness of the actual geometric Schubert fiber

A finite algebra over an algebraically closed field is reduced exactly
when it has no nontrivial vertical tangent. Pasting the two pullback
squares transports this criterion to the geometric fiber itself.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open ThreePlane.Cover ThreePlane.Trait ThreePlane.LocalLength
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ThreePlane.Frame MvPolynomial Module
open scoped TensorProduct

variable {R L ι : Type} [CommRing R] [Field L] [IsAlgClosed L] {n k m : ℕ}
    {M : ArrayRows ι k n R} {y : Spec ↧L ⟶ Spec ↧R}
    {B : Type} [CommRing B] [Algebra L B] [Module.Finite L B]

/-- The evaluation map on a finite reduced fiber detects every element. -/
theorem FiberAlgebra.not_branch_iff_reduced (T : FiberAlgebra M m y B) :
    ¬ Branch (projection M m) y ↔ _root_.IsReduced B := by
  constructor
  · intro h
    let e := ordinaryEquiv (T.no_first h)
    exact isReduced_of_injective e e.injective
  intro h
  have := IsArtinianRing.of_finite L B
  apply T.not_branch_iff.mpr
  let e := AlgHom.pi (fun π : B →ₐ[L] L => π)
  have hi : Function.Injective e := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply (IsArtinianRing.equivPi B).injective
    rw [map_zero]
    funext I
    obtain ⟨π,hπ⟩ := exists_augmentation_over (Ω := L) I.asIdeal I.isMaximal.ne_top
    have hm := I.isMaximal.eq_of_le
      (show augIdeal π ≠ ⊤ from Ideal.IsMaximal.ne_top inferInstance) hπ
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [hm]
    exact congrFun hx π
  let E := AlgEquiv.ofBijective e ⟨hi, evaluation_surjective⟩
  let := Fintype.ofFinite (B →ₐ[L] L)
  rw [E.toLinearEquiv.finrank_eq, finrank_pi, Nat.card_eq_fintype_card]

/-- The criterion on the scheme pullback at any point of a finite trait chart. -/
theorem chart_not_branch_iff_reduced {b : Spec ↧R} [Algebra (Trait.Ring b) L]
    {S : Type} [CommRing S] [Algebra (Trait.Ring b) S] [Module.Finite (Trait.Ring b) S]
    (C : Chart (projection M m) b S) :
    ¬ Branch (projection M m) (point b L) ↔
      AlgebraicGeometry.IsReduced (pullback (projection M m) (point b L)) := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap (Trait.Ring b) S))
  let v := Spec.map (CommRingCat.ofHom (algebraMap (Trait.Ring b) L))
  let e : pullback (projection M m) (point b L) ≅ Spec ↧(L ⊗[Trait.Ring b] S) :=
    ((IsPullback.of_hasPullback g v).paste_horiz C.pb).isoPullback.symm ≪≫
      pullbackSymmetry g v ≪≫ pullbackSpecIso (Trait.Ring b) L S
  rw [FiberAlgebra.not_branch_iff_reduced (specialAlgebra C L), ← affine_isReduced_iff ↧(L ⊗[Trait.Ring b] S)]
  exact ⟨fun _ => isReduced_of_isOpenImmersion e.hom,
    fun _ => isReduced_of_isOpenImmersion e.inv⟩

variable {K : Type} [Field K] [CharZero K] [Algebra K L] [Fintype ι]
    {a : ι → Fin k → ℕ} {x : ↥(strictIndices ι n) → L}

/-- At a height-one tuple the intrinsic branch test detects exactly the
nonreduced geometric fibers of the original Schubert projection. -/
theorem incidence_branch_iff_nonreduced (s : Shape a n m) (hk : k ≤ 3)
    (p : ∃ H, Solution (geometricCell K ι n) a m H)
    (ht : (aeval (R := K) x).ker.height = 1) :
    Branch (schubertMap K n m a) (Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom)) ↔
      ¬ AlgebraicGeometry.IsReduced (pullback (schubertMap K n m a)
        (Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom))) := by
  apply not_iff_not.mp
  rw [not_not]
  let y := (aeval (R := K) x).toRingHom
  obtain ⟨_,_,he⟩ := affine_special y
  obtain ⟨S,_,_,_,_,_,_,⟨C⟩⟩ :=
    incidence_normal_trait s hk p (affine_prime y) (by rw [affine_prime_ideal]; exact ht)
  rw [← he]
  exact chart_not_branch_iff_reduced C

/-- The nonreduced geometric fibers are exactly those with fewer distinct planes. -/
theorem nonreduced_iff_drop (s : Shape a n m) (hk : k ≤ 3)
    (p : ∃ H, Solution (geometricCell K ι n) a m H)
    (ht : (aeval (R := K) x).ker.height = 1) :
    ¬ AlgebraicGeometry.IsReduced (pullback (schubertMap K n m a)
        (Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom))) ↔
      Nat.card ↥(solutions (cellFrame (cellOver L x)) a m) <
        Nat.card ↥(solutions (geometricCell K ι n) a m) :=
  (incidence_branch_iff_nonreduced s hk p ht).symm.trans (incidence_branch_iff s p ht hk)

/-- Nonreducedness gives a transposition on scheme points and on planes. -/
theorem monodromy_of_nonreduced (s : Shape a n m) (hk : k ≤ 3)
    (p : ∃ H, Solution (geometricCell K ι n) a m H)
    (ht : (aeval (R := K) x).ker.height = 1)
    (h : ¬ AlgebraicGeometry.IsReduced (pullback (schubertMap K n m a)
      (Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom)))) :
    HasSwap (incidenceAction K n m a) ∧ HasSwap (geometricAction K n m a) := by
  have hb := (incidence_branch_iff_nonreduced s hk p ht).mpr h
  exact ⟨(scheme_monodromy s p ht hk hb).1, (incidence_monodromy s p ht hk hb).1⟩

end ThreePlane.Bridge
