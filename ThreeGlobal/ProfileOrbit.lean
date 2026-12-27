module

public import ThreeGlobal.ProfilePath
public import ThreeGlobal.ProfilePosition
public import ThreeGlobal.ProfilePositionMarks
public import ThreeGlobal.ProfileExact
public import ThreeGlobal.Free
import Mathlib.Algebra.MvPolynomial.Division

/-!
# Ordered pairs over the generic flag field

The complete invariant consists of the dimension of the common plane and
its dimensions at the prescribed steps. Equality gives a single integral
family of framed pairs. Its two specializations have the same prime kernel
on the finite ordered-pair algebra, hence are simultaneously conjugate.
The auxiliary trait is used only to choose a finite chart at the generic point.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Profile

open AlgebraicGeometry CategoryTheory MvPolynomial Module
open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Pair ThreePlane.Trait ThreePlane.Cover
open ThreePlane.Place ThreePlane.Duality

variable {K ι : Type} [Field K] {k n m : ℕ} {a : ι → Fin k → ℕ}

/-- The profile of an actual ordered pair, with no choice of bases. -/
def profile (P Q : ↥(solutions (geometricCell K ι n) a m)) : ℕ × (ι → Fin k → ℕ) :=
  ordinary (geometricCell K ι n) a m P.val Q.val

theorem invariant (σ : Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n)
    (P Q : ↥(solutions (geometricCell K ι n) a m)) :
    profile (geometricAction K n m a σ P) (geometricAction K n m a σ Q) = profile P Q := by
  change ordinary _ a m (conjugatePlane σ P.val) (conjugatePlane σ Q.val) = _
  unfold profile ordinary
  rw [← conjugatePlane_inf, conjugatePlane_finrank]
  exact Prod.ext rfl (funext fun i => funext fun j =>
    (fixedEntries_geometricCell K ι n).intersection σ (P.val ⊓ Q.val) i _)

variable [CharZero K] [Fintype ι]

set_option maxHeartbeats 1800000 in
theorem simultaneous (s : Shape a n m)
    (P Q U V : ↥(solutions (geometricCell K ι n) a m))
    (hpq : profile P Q = profile U V) :
    ∃ σ, geometricAction K n m a σ P = U ∧ geometricAction K n m a σ Q = V := by
  by_cases hk0 : k = 0
  · have bot (W : ↥(solutions (geometricCell K ι n) a m)) : W.val = ⊥ :=
      Submodule.finrank_eq_zero.mp (W.property.1.trans hk0)
    refine ⟨1, ?_⟩
    rw [map_one]
    exact ⟨Subtype.ext ((bot P).trans (bot U).symm), Subtype.ext ((bot Q).trans (bot V).symm)⟩
  by_cases hm0 : m = 0
  · have top (W : ↥(solutions (geometricCell K ι n) a m)) : W.val = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [W.property.1]
      simp [s.size, hm0]
    refine ⟨1, ?_⟩
    rw [map_one]
    exact ⟨Subtype.ext ((top P).trans (top U).symm), Subtype.ext ((top Q).trans (top V).symm)⟩
  have harea : ∑ i, ∑ j, a i j ≠ 0 := s.area.trans_ne (mul_ne_zero hk0 hm0)
  obtain ⟨i, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero harea
  have hn := s.size
  let t : ↥(strictIndices ι n) := ⟨(i, ⟨0, by omega⟩, ⟨1, by omega⟩), Nat.zero_lt_one⟩
  have hp : Prime (X t : CellRing K ι n) := MvPolynomial.prime_X
  let q : Ideal (CellRing K ι n) := Ideal.span {X t}
  have : q.IsPrime := Ideal.isPrime_span_singleton_of_prime hp
  have ht : q.height = 1 := Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_iff_ne_zero.mpr hp.ne_zero) hp.not_isUnit
  let b : Spec ↧(CellRing K ι n) := (⟨q, inferInstance⟩ : PrimeSpectrum _)
  obtain ⟨S,_,_,_,_,_,_,⟨C⟩⟩ := normal_trait_all s ⟨P.val, P.property⟩ b ht
  obtain ⟨_,_,_,_,hg⟩ := affine_generic (CellField K ι n) (Generic K ι n) b
  have : IsDiscreteValuationRing (Ring b) := affine_dvr b ht
  have rows := generic_rows K n m a
  rw [← hg] at rows
  let e := genericPlanes C rows s.size
  obtain ⟨π, rfl⟩ := e.surjective P
  obtain ⟨ρ, rfl⟩ := e.surjective Q
  obtain ⟨u, rfl⟩ := e.surjective U
  obtain ⟨v, rfl⟩ := e.surjective V
  obtain ⟨x, hx, geo, hx'⟩ := generic_entries K ι n
  have he : point b (Generic K ι n) = Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom) := by
    rw [hx']
    exact hg
  have ex (p : S →ₐ[Ring b] Generic K ι n) :
      ExactPlane a m (cellOver (Generic K ι n) x) (chartPlane C p) :=
    independent_exact s hx (testPlane C p.toRingHom) (chartPlane_cuts he C p)
  let Y : Bases ι n (Generic K ι n) := fun _ _ => 1
  obtain ⟨z, hz⟩ := matches_exists s (ex π) (ex ρ) (endpoint C he π ρ) Y
  obtain ⟨z', hz'⟩ := matches_exists s (ex u) (ex v) (endpoint C he u v) Y
  have hc : code z = code z' := by
    apply (code_eq_iff_ordinary (ex π) (ex ρ) (ex u) (ex v) hz hz').mpr
    rw [← geo]
    exact hpq
  have hi : Function.Injective (algebraMap (Ring b) (Generic K ι n)) := by
    rw [IsScalarTower.algebraMap_eq (Ring b) (CellField K ι n) _]
    exact (algebraMap (CellField K ι n) _).injective.comp (IsFractionRing.injective _ _)
  have hk := kernel_of_link C he π ρ hi u v ex hz hz' (linked_of_aligned (aligned_of_code hc))
  obtain ⟨σ,hσ,hτ⟩ := conjugate_pair (CellField K ι n) π ρ u v hk
  have eqv := equivariant_of_natural (fixedEntries_geometricCell K ι n) e
    (genericPlanes_natural C rows s.size)
  exact ⟨σ, (eqv σ π).symm.trans (congrArg e hσ), (eqv σ ρ).symm.trans (congrArg e hτ)⟩

/-- Classification of ordered-pair orbits, including the diagonal. -/
theorem orbit_iff (s : Shape a n m) (P Q U V : ↥(solutions (geometricCell K ι n) a m)) :
    (∃ σ, geometricAction K n m a σ P = U ∧ geometricAction K n m a σ Q = V) ↔
      profile P Q = profile U V := by
  refine ⟨?_, simultaneous s P Q U V⟩
  rintro ⟨σ, rfl, rfl⟩
  exact (invariant σ P Q).symm

/-- Generous transitivity, with no small-rank hypothesis. -/
theorem swap_pair (s : Shape a n m) (P Q : ↥(solutions (geometricCell K ι n) a m)) :
    ∃ σ, geometricAction K n m a σ P = Q ∧ geometricAction K n m a σ Q = P :=
  simultaneous s P Q Q P (ordinary_swap _ _ _ _ _)

end ThreePlane.Profile
