module

public import Schubert.Framed

@[expose] public section

/-!
# A polynomial parametrization of rows annihilating a vector

The same row formula works over a polynomial ring and after specialization.
Over a field, every row annihilating a nonzero vector is obtained by choosing
a normalizing functional and leaving the row itself unchanged.
-/

namespace Schubert.Param

variable {R S β : Type*} [CommRing R] [CommRing S] [Fintype β]

/-- Adjust a row to annihilate w without dividing by a coordinate of w. -/
def adjust (w z b : β → R) : β → R :=
  (z ⬝ᵥ w) • b - (b ⬝ᵥ w) • z

theorem adjust_orthogonal (w z b : β → R) : adjust w z b ⬝ᵥ w = 0 := by
  rw [adjust, sub_dotProduct, smul_dotProduct, smul_dotProduct,
    smul_eq_mul, smul_eq_mul, mul_comm, sub_self]

theorem adjust_fixed (w z b : β → R) (hz : z ⬝ᵥ w = 1) (hb : b ⬝ᵥ w = 0) :
    adjust w z b = b := by
  rw [adjust, hz, hb, one_smul, zero_smul, sub_zero]

theorem map_adjust (φ : R →+* S) (w z b : β → R) :
    φ ∘ adjust w z b = adjust (φ ∘ w) (φ ∘ z) (φ ∘ b) := by
  funext i
  simp only [Function.comp_apply, adjust, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    map_sub, map_mul, RingHom.map_dotProduct]

variable {K J : Type*} [Field K]

theorem exists_normalizer (w : β → K) (hw : w ≠ 0) : ∃ z, z ⬝ᵥ w = 1 := by
  classical
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hw
  exact ⟨Pi.single r (w r)⁻¹, (single_dotProduct w _ _).trans (inv_mul_cancel₀ hr)⟩

theorem row_zero [DecidableEq β] (L : (β → K) →ₗ[K] (J → K)) (w : β → K)
    (hw : L w = 0) (j : J) : (fun r ↦ L (Pi.single r 1) j) ⬝ᵥ w = 0 := by
  have basis : ∑ r, w r • (Pi.single r 1 : β → K) = w := by
    funext q
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← basis, map_sum] at hw
  rw [dotProduct_comm]
  simpa only [dotProduct, map_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Pi.zero_apply] using congrFun hw j

end Schubert.Param
