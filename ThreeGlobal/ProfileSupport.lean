module

public import ThreeGlobal.ProfileSupportRealize

/-!
# The polynomial criterion for independent arrows

Specializing at an actual pair proves necessity. In the other direction
the fraction field of the polynomial ring supplies both the independent
arrows and invertible vertex bases. No finiteness or characteristic
hypothesis is needed for this equivalence.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile

open Matrix ThreePlane.Pair MvPolynomial

variable {K ι : Type} [Field K] {n k : ℕ} {h : ι → Fin (n+1) → ℕ}
    {d : ArmVertex ι n → ℕ}

theorem test_of_free (u : FreeOccurrence K h k d) : Test K h k d := by
  obtain ⟨L,_,_,z,ha,hz⟩ := u
  obtain ⟨x,hx⟩ := exists_specialization z hz
  refine ⟨hz ▸ feasible_of_code z, ?_⟩
  apply AlgebraicIndependent.of_comp (aeval x)
  have he : (aeval (R := K) x) ∘ template K h k d = entries z.ar := by
    funext t
    rw [Function.comp_apply, aeval_template, hx, entries, matrixOf_pair]
  rw [he]
  exact ha

theorem free_of_test (u : Test K h k d) : FreeOccurrence K h k d := by
  let R := MvPolynomial (Vars ι n) K
  let L := FractionRing R
  let w := IsScalarTower.toAlgHom K R L
  have hi : Function.Injective w := IsFractionRing.injective R L
  let x : Vars ι n → L := w ∘ X
  have hu (v) : IsUnit (vertexMatrix x v) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    change (w.toRingHom.mapMatrix (vertexMatrix X v)).det ≠ 0
    rw [← RingHom.map_det]
    exact fun hz => vertexMatrix_det_ne_zero K v (hi (hz.trans (map_zero w).symm))
  obtain ⟨z,hz,hm⟩ := pair_of_specialization u.1 x hu
  refine ⟨L,inferInstance,inferInstance,z,?_,hz⟩
  have he : entries z.ar = w ∘ template K h k d := by
    funext t
    rw [entries, matrixOf_pair, hm]
    exact (map_template w.toRingHom t).symm
  rw [he]
  exact u.2.map hi.injOn

/-- The stated polynomial test classifies all profiles realized with
algebraically independent arrow entries over some extension of K. -/
theorem free_iff_test (K : Type) [Field K] {ι : Type} {n : ℕ}
    (h : ι → Fin (n+1) → ℕ) (k : ℕ) (d : ArmVertex ι n → ℕ) :
    FreeOccurrence K h k d ↔ Test K h k d :=
  ⟨test_of_free,free_of_test⟩

end ThreePlane.Profile
