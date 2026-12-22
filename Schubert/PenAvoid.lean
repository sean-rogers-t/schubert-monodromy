module

public import Schubert.PenAvoidPrincipal
public import Schubert.GenericPoint
import Mathlib.Algebra.MvPolynomial.Division

@[expose] public section

/-! # Generic pencils avoid every closed set of codimension at least two

To eliminate a scalar parameter, extend the ideal of the bad set to a
prime disjoint from all nonzero polynomials in the base parameters. At
its generic point the base coordinates are independent. The resulting
pencil has principal relations at every scalar, a contradiction.

One nonzero polynomial in the base parameters works simultaneously
for all finite scalars, the point at infinity and every field extension.
-/

noncomputable section
namespace Schubert.PenAvoid
open MvPolynomial Elimination Derivative

universe u
variable {k σ τ J : Type u} [Field k]

/-- If a closed set contains no point over an independent tuple, its
projection lies in the zero set of a single nonzero polynomial. -/
theorem eliminate (f : σ → τ) (F : Set (MvPolynomial τ k))
    (h : ∀ (E : Type u) [Field E] [Algebra k E] (y : τ → E),
      AlgebraicIndependent k (y ∘ f) → ∃ p ∈ F, aeval y p ≠ 0) :
    ∃ R : MvPolynomial σ k, R ≠ 0 ∧ ∀ (K : Type u) [Field K] [Algebra k K] (y : τ → K),
      aeval (y ∘ f) R ≠ 0 → ∃ p ∈ F, aeval y p ≠ 0 := by
  let I := Ideal.span F
  let S := (nonZeroDivisors (MvPolynomial σ k)).map (rename f)
  have meet : ¬ Disjoint (I : Set (MvPolynomial τ k)) (S : Set (MvPolynomial τ k)) := by
    intro hd
    obtain ⟨P,hP,le,dis⟩ := I.exists_le_prime_disjoint S hd
    have ind : AlgebraicIndependent k (genericCoords P ∘ f) := by
      apply algebraicIndependent_iff.mpr
      intro p hp
      rw [← aeval_rename,aeval_genericCoords,IsFractionRing.to_map_eq_zero_iff,
        Ideal.Quotient.eq_zero_iff_mem] at hp
      by_contra hn
      exact Set.disjoint_left.mp dis hp ⟨p,mem_nonZeroDivisors_iff_ne_zero.mpr hn,rfl⟩
    obtain ⟨p,hp,hn⟩ := h _ _ ind
    rw [aeval_genericCoords,Ne,IsFractionRing.to_map_eq_zero_iff,
      Ideal.Quotient.eq_zero_iff_mem] at hn
    exact hn (le (Ideal.subset_span hp))
  obtain ⟨_,hr,R,hR,rfl⟩ := Set.not_disjoint_iff.mp meet
  refine ⟨R,mem_nonZeroDivisors_iff_ne_zero.mp hR,?_⟩
  intro K _ _ y hy
  by_contra! bad
  have le : I ≤ RingHom.ker (aeval y : MvPolynomial τ k →ₐ[k] K).toRingHom :=
    Ideal.span_le.mpr (fun p hp => bad p hp)
  exact hy ((aeval_rename f y R).symm.trans (le hr))

/-- Elimination after a polynomial substitution whose generic values
have a principal relation ideal. -/
theorem avoid_substitution (f : σ → τ) (z : J → MvPolynomial τ k)
    (F : Set (MvPolynomial J k))
    (h : ∀ (E : Type u) [Field E] [Algebra k E] (y : J → E),
      Principal k y → ∃ p ∈ F, aeval y p ≠ 0)
    (hz : ∀ (E : Type u) [Field E] [Algebra k E] (y : τ → E),
      AlgebraicIndependent k (y ∘ f) → Principal k (fun i => aeval y (z i))) :
    ∃ R : MvPolynomial σ k, R ≠ 0 ∧ ∀ (K : Type u) [Field K] [Algebra k K] (y : τ → K),
      aeval (y ∘ f) R ≠ 0 → ∃ p ∈ F, aeval (fun i => aeval y (z i)) p ≠ 0 := by
  have h' (E : Type u) [Field E] [Algebra k E] (y : τ → E)
      (hi : AlgebraicIndependent k (y ∘ f)) : ∃ p ∈ aeval z '' F, aeval y p ≠ 0 := by
    obtain ⟨p,hp,hn⟩ := h E _ (hz E y hi)
    exact ⟨_,⟨p,hp,rfl⟩,by rwa [comp_aeval_apply]⟩
  obtain ⟨R,hR,avoids⟩ := eliminate f _ h'
  refine ⟨R,hR,?_⟩
  intro K _ _ y hy
  obtain ⟨_,⟨p,hp,rfl⟩,hn⟩ := avoids K y hy
  exact ⟨p,hp,by rwa [comp_aeval_apply] at hn⟩

variable [Finite J] (e : J → Prop) [DecidablePred e]

/-- A generic pencil misses a closed set containing no principal tuple. -/
theorem avoid (F : Set (MvPolynomial J k))
    (h : ∀ (E : Type u) [Field E] [Algebra k E] (y : J → E),
      Principal k y → ∃ p ∈ F, aeval y p ≠ 0) :
    ∃ R : MvPolynomial (J ⊕ J) k, R ≠ 0 ∧
      ∀ (K : Type u) [Field K] [Algebra k K] (x v : J → K), aeval (Sum.elim x v) R ≠ 0 →
        (∀ t : K, ∃ p ∈ F, aeval (affine e x v t) p ≠ 0) ∧
        ∃ p ∈ F, aeval (infty e x v) p ≠ 0 := by
  let T := Option (J ⊕ J)
  let x₀ : J → MvPolynomial T k := fun j => X (some (.inl j))
  let v₀ : J → MvPolynomial T k := fun j => X (some (.inr j))
  let z := affine e x₀ v₀ (X none)
  let w := infty e x₀ v₀
  have eq (K : Type u) [Field K] [Algebra k K] (y : T → K) :
      (fun i => aeval y (z i)) = affine e (fun j => y (some (.inl j)))
        (fun j => y (some (.inr j))) (y none) := by
    funext j
    by_cases hj : e j <;> simp [z,affine,hj,x₀,v₀]
  have eq' (K : Type u) [Field K] [Algebra k K] (y : T → K) :
      (fun i => aeval y (w i)) = infty e (fun j => y (some (.inl j)))
        (fun j => y (some (.inr j))) := by
    funext j
    by_cases hj : e j <;> simp [w,infty,hj,x₀,v₀]
  have split (K : Type u) (y : T → K) :
      y ∘ some = Sum.elim (fun j => y (some (.inl j))) (fun j => y (some (.inr j))) := by
    funext j
    cases j <;> rfl
  obtain ⟨P,hP,good⟩ := avoid_substitution some z F h (by
    intro K _ _ y hi
    rw [split] at hi
    rw [eq]
    exact principal_affine e hi _)
  obtain ⟨Q,hQ,last⟩ := avoid_substitution some w F h (by
    intro K _ _ y hi
    rw [split] at hi
    rw [eq']
    exact principal_independent (independent_infty e hi))
  refine ⟨P * Q,mul_ne_zero hP hQ,?_⟩
  intro K _ _ x v hn
  rw [map_mul] at hn
  let y : K → T → K := fun t j => j.elim t (Sum.elim x v)
  constructor
  · intro t
    have hg := good K (y t) (left_ne_zero_of_mul hn)
    rw [eq] at hg
    exact hg
  · have hg := last K (y 0) (right_ne_zero_of_mul hn)
    rw [eq'] at hg
    exact hg

/-- No nonunit polynomial divides all the defining equations. -/
theorem avoid_family (F : Set (MvPolynomial J k))
    (h : ∀ d : MvPolynomial J k, (∀ p ∈ F, d ∣ p) → IsUnit d) :
    ∃ R : MvPolynomial (J ⊕ J) k, R ≠ 0 ∧
      ∀ (K : Type u) [Field K] [Algebra k K] (x v : J → K), aeval (Sum.elim x v) R ≠ 0 →
        (∀ t : K, ∃ p ∈ F, aeval (affine e x v t) p ≠ 0) ∧
        ∃ p ∈ F, aeval (infty e x v) p ≠ 0 := by
  apply avoid e F
  rintro E _ _ y ⟨d,hd⟩
  by_contra! bad
  have hu := h d (fun p hp => (hd p).mp (bad p hp))
  exact (hu.map (aeval y)).ne_zero ((hd d).mpr dvd_rfl)

/-- In positive ambient dimension it suffices to test irreducible divisors.
The nonempty index ensures the polynomial ring itself is not a field. -/
theorem avoid_irreducible [Nonempty J] (F : Set (MvPolynomial J k))
    (h : ∀ d : MvPolynomial J k, Irreducible d → ∃ p ∈ F, ¬d ∣ p) :
    ∃ R : MvPolynomial (J ⊕ J) k, R ≠ 0 ∧
      ∀ (K : Type u) [Field K] [Algebra k K] (x v : J → K), aeval (Sum.elim x v) R ≠ 0 →
        (∀ t : K, ∃ p ∈ F, aeval (affine e x v t) p ≠ 0) ∧
        ∃ p ∈ F, aeval (infty e x v) p ≠ 0 := by
  apply avoid_family e F
  intro d hd
  by_contra hu
  have ex : ∃ f, Irreducible f ∧ f ∣ d := by
    by_cases hn : d = 0
    · obtain ⟨i⟩ := ‹Nonempty J›
      exact ⟨X i,prime_X.irreducible,hn.symm ▸ dvd_zero _⟩
    exact WfDvdMonoid.exists_irreducible_factor hu hn
  obtain ⟨f,hf,he⟩ := ex
  obtain ⟨p,hp,hp'⟩ := h f hf
  exact hp' (he.trans (hd p hp))

/-- The two-equation case needs only relative primality in the UFD. -/
theorem avoid_pair (p q : MvPolynomial J k) (h : IsRelPrime p q) :
    ∃ R : MvPolynomial (J ⊕ J) k, R ≠ 0 ∧
      ∀ (K : Type u) [Field K] [Algebra k K] (x v : J → K), aeval (Sum.elim x v) R ≠ 0 →
        (∀ t : K, aeval (affine e x v t) p ≠ 0 ∨ aeval (affine e x v t) q ≠ 0) ∧
        (aeval (infty e x v) p ≠ 0 ∨ aeval (infty e x v) q ≠ 0) := by
  simpa only [Set.exists_mem_insert,Set.exists_mem_singleton] using
    avoid_family e {p,q} (fun _ hd => h (hd p (by simp)) (hd q (by simp)))

end Schubert.PenAvoid
