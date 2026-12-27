module

public import ThreeGlobal.ProfileOrbit
public import ThreeBridge.SchemeAction

/-!
# Consequences of the classification of realized profiles

A permutation of the solutions can be recognized on any ordered pair by
its two intersection profiles. In particular all orbitals are symmetric,
and the algebra of invariant matrices is commutative.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Trait ThreePlane.Cover ThreePlane.Place

variable {K ι : Type} [Field K] {k n m : ℕ} {a : ι → Fin k → ℕ}

/-- The set of realized off-diagonal profiles. -/
def distinct (K : Type) [Field K] (n m : ℕ) (a : ι → Fin k → ℕ) :
    Set (ℕ × (ι → Fin k → ℕ)) :=
  {c | ∃ P Q : ↥(solutions (geometricCell K ι n) a m), P ≠ Q ∧ profile P Q = c}

theorem first_eq_iff (P Q : ↥(solutions (geometricCell K ι n) a m)) :
    (profile P Q).1 = k ↔ P = Q := by
  refine ⟨fun h => ?_, ?_⟩
  · change Module.finrank (Generic K ι n) ↥(P.val ⊓ Q.val) = k at h
    have hp := Submodule.eq_of_le_of_finrank_eq (inf_le_left (a := P.val) (b := Q.val))
      (h.trans P.property.1.symm)
    have hq := Submodule.eq_of_le_of_finrank_eq (inf_le_right (a := P.val) (b := Q.val))
      (h.trans Q.property.1.symm)
    exact Subtype.ext (hp.symm.trans hq)
  rintro rfl
  change Module.finrank (Generic K ι n) ↥(P.val ⊓ P.val) = k
  rw [inf_idem]
  exact P.property.1

variable [CharZero K] [Fintype ι]

theorem twice_iff_subsingleton (s : Shape a n m) :
    Twice (geometricAction K n m a) ↔ (distinct K n m a).Subsingleton := by
  constructor
  · rintro t _ ⟨P,Q,h,rfl⟩ _ ⟨U,V,h',rfl⟩
    exact (orbit_iff s P Q U V).mp (t P Q U V h h')
  intro h P Q U V h₁ h₂
  exact simultaneous s P Q U V (h ⟨P,Q,h₁,rfl⟩ ⟨U,V,h₂,rfl⟩)

/-- Classification on the scheme-point action itself. -/
theorem incidence_orbit_iff (s : Shape a n m)
    (P Q U V : GeoPoints (schubertMap K n m a) (Generic K ι n)) :
    (∃ σ, incidenceAction K n m a σ P = U ∧ incidenceAction K n m a σ Q = V) ↔
      let e := fieldLifts (generic_rows K n m a) s.size
      profile (e P) (e Q) = profile (e U) (e V) := by
  let e := fieldLifts (generic_rows K n m a) s.size
  change _ ↔ profile (e P) (e Q) = profile (e U) (e V)
  rw [← orbit_iff s]
  refine exists_congr fun σ => ?_
  have h (x) : e (incidenceAction K n m a σ x) = geometricAction K n m a σ (e x) :=
    incidence_equivariant K a s.size σ x
  rw [← h, ← h, e.injective.eq_iff, e.injective.eq_iff]

/-- The centralizer algebra is commutative. Over the complex numbers this
is the criterion for a multiplicity-free permutation character. -/
theorem invariant_matrices_commute (s : Shape a n m) {R : Type*} [CommSemiring R]
    [Fintype ↥(solutions (geometricCell K ι n) a m)]
    (A B : Matrix ↥(solutions (geometricCell K ι n) a m)
      ↥(solutions (geometricCell K ι n) a m) R)
    (hA : ∀ σ P Q, A (geometricAction K n m a σ P) (geometricAction K n m a σ Q) = A P Q)
    (hB : ∀ σ P Q, B (geometricAction K n m a σ P) (geometricAction K n m a σ Q) = B P Q) :
    A * B = B * A := by
  have hsymm (P Q) : A P Q = A Q P ∧ B P Q = B Q P := by
    obtain ⟨σ,h,k⟩ := swap_pair (K := K) s P Q
    exact ⟨(hA σ P Q).symm.trans (by rw [h,k]), (hB σ P Q).symm.trans (by rw [h,k])⟩
  ext P Q
  obtain ⟨σ,h,h'⟩ := swap_pair s P Q
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine Fintype.sum_equiv (geometricAction K n m a σ) _ _ fun T => ?_
  calc
    _ = B T Q * A P T := mul_comm _ _
    _ = B Q T * A T P := by rw [(hsymm T Q).2, (hsymm P T).1]
    _ = _ := by rw [← hB σ Q T, ← hA σ T P, h, h']

end ThreePlane.Profile
