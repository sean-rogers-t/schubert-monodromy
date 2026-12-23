module

public import ThreeTest.Closed
public import ThreeTest.Pull
public import ThreeFlags.Divisor

/-!
# An affine comparison by a closed immersion

A surjective map from a graph chart onto the special fiber algebra,
and one nonzero tangent there, suffice. We do not assume a bijection with
solutions, equality of the equations, any local lengths, or that the given
solution is critical. The comparison itself remains a hypothesis.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Frame

open Cover Module Affine LocalLength MvPolynomial
open scoped TensorProduct

variable {K L E₀ ι : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]
  [Field E₀] [Fintype ι] [IsAlgClosed L]
  {n k m : ℕ} {a : ι → Fin k → ℕ} {g : ι → Frame L (Fin n)}
  {H : Submodule L (Fin n → L)}

theorem Solution.closed_count {B : Type*} [CommRing B] [Algebra L B] [Algebra.FiniteType L B]
    (h : Solution g a m H) (r : Retraction H)
    (p : Shape a n m) (w : Positive E₀ a n m) (d : Divisorial K g) (hk : k ≤ 3)
    (φ : Solution.ringAt r g a m →ₐ[L] B) (hφ : Function.Surjective φ)
    (π : B →ₐ[L] L) (he : π.comp φ = h.pointAt r)
    (v : B →ₗ[L] L) (hv : First π v) (hn : v ≠ 0) :
    Critical H (steps g a m) ∧ Nat.card (B →ₐ[L] L) + 1 = finrank L B := by
  obtain ⟨hc,hs,hno,hr⟩ := h.pull_conditions r p w d hk φ hφ he hv hn
  exact ⟨hc,closed_card_add_one_eq_finrank φ hφ hv hn hs hno hr⟩

variable (R S F E : Type*) [CommRing R] [CommRing S] [Algebra R S]
  [Field F] [Algebra R F] [Field E] [Algebra F E] [Algebra R E] [IsScalarTower R F E]
  [IsDomain R] [IsDomain S] [Module.Finite R S] [FaithfulSMul R S]
  [IsIntegrallyClosed R] [IsIntegrallyClosed S] [Module.Free R S]
  [CharZero F] [IsFractionRing R F] [IsAlgClosure F E]
  [Algebra R L] [CharZero L] [Algebra K E₀]
  {g₀ : ι → Frame E₀ (Fin n)}

theorem swap_of_closed_chart (p : Shape a n m)
    (hi : AlgebraicIndependent K (flagEntries g₀)) (h₀ : ∃ P, Solution g₀ a m P)
    (ht : (aeval (R := K) (flagEntries g)).ker.height = 1) (hk : k ≤ 3)
    (h : Solution g a m H) (r : Retraction H)
    (φ : Solution.ringAt r g a m →ₐ[L] (L ⊗[R] S)) (hφ : Function.Surjective φ)
    (π : (L ⊗[R] S) →ₐ[L] L) (he : π.comp φ = h.pointAt r)
    (v : (L ⊗[R] S) →ₗ[L] L) (hv : First π v) (hn : v ≠ 0) :
    Critical H (steps g a m) ∧ HasSwap (genericAction R S F E) ∧
      (Twice (genericAction R S F E) → Function.Surjective (genericAction R S F E)) := by
  obtain ⟨hc,count⟩ := h.closed_count r p (positive_of_independent hi h₀)
    (divisorial_of_height_one ht) hk φ hφ π he v hv hn
  have length : Nat.card (S →ₐ[R] L) + 1 = finrank L (L ⊗[R] S) := by
    rw [Nat.card_congr (AlgHom.liftEquiv R L S L)]
    exact count
  obtain ⟨s,hfin⟩ := swap_of_length R S F E L length
  exact ⟨hc, s, fun dt => Cover.symmetric _ dt s⟩

end ThreePlane.Frame
