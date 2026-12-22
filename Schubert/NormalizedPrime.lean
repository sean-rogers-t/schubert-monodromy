module

public import Schubert.NormalizedDivisor
public import Schubert.UniquePrime
public import Schubert.NormalizeRelation
public import Schubert.Specialization
public import Schubert.GenericPoint

@[expose] public section

/-!
# At most one surviving prime on a fixed normalized chart

Take the kernel of substitution of the normalized rational
parametrization. This ideal depends on the chart and the ground field
alone. Every qualifying height-one prime equals it, by specializing
the rational expressions at a point where the denominators are units.
-/

noncomputable section
namespace Schubert.Slice
open Framed Derivative MvPolynomial Param Augmented

variable {k K ι α β δ V : Type*} [Field k] [Field K] [Algebra k K] [Infinite K]
  [Fintype ι] [Fintype α] [Fintype β] [DecidableEq ι] [DecidableEq α] [DecidableEq β]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {a : ι → ℕ} {v : ι → α → K} {N : Equations K ι β a} {extra : δ → K}
  {p : ι → α} {q : ∀ i, Fin (Fintype.card β - a i) → β}
  {inc : (α → K) →ₗ[K] V} {inputs : ι → Submodule K V}

/-- The fixed rational tuple used for every qualifying component. -/
def rationalPoint (k δ : Type*) [Field k] (p : ι → α)
    (q : ∀ i, Fin (Fintype.card β - a i) → β) :
    Index p q δ → FractionRing (RingP k α β ι δ a) :=
  fun j => normalize (algebraMap _ _) (point k α β δ a) p q j.val

/-- The right side contains no data from the proposed divisor. -/
theorem unique_prime (e : (ι × β) ≃ Out α β ι a)
    (norm : Normalized v N p q) (prime : GenericDivisor k (coords v N extra p q))
    (fiber : FiberData inc inputs a v (Fintype.card β))
    (pos : ∀ i, 0 < a i)
    (singular : aeval (coords v N extra p q) (equation k δ p q e) = 0) :
    RingHom.ker (aeval (coords v N extra p q) :
        MvPolynomial (Index p q δ) k →ₐ[k] K).toRingHom =
    RingHom.ker (aeval (rationalPoint k δ p q) :
        MvPolynomial (Index p q δ) k →ₐ[k] FractionRing (RingP k α β ι δ a)).toRingHom := by
  obtain ⟨⟨f,_,_,hsq⟩,_,_,spans,u,hu,live,rel,coeff⟩ :=
    Slice.divisor_theorem e norm prime fiber pos singular
  obtain ⟨E,hm,hs⟩ := specialize k v N extra spans u live rel coeff
  have hw : relation k α β δ a ≠ 0 := by
    intro eq
    apply hu
    funext i r
    have he := congrArg (fun M => M i r) hm
    rw [eq] at he
    exact he.symm.trans (map_zero E)
  let R := RingP k α β ι δ a
  let F := FractionRing R
  let ιR : R →ₐ[k] F := IsScalarTower.toAlgHom k R F
  have hi : Function.Injective ιR := IsFractionRing.injective R F
  obtain ⟨hd,he,hspec⟩ :=
    specializes ιR.toRingHom hi E.toRingHom (point k α β δ a) norm extra hs
  let P : MvPolynomial (Index p q δ) k →ₐ[k] F := aeval (rationalPoint k δ p q)
  let Q : MvPolynomial (Index p q δ) k →ₐ[k] K := aeval (coords v N extra p q)
  have hP : (RingHom.ker P.toRingHom).IsPrime := RingHom.ker_isPrime _
  have hQ : (RingHom.ker Q.toRingHom).IsPrime := RingHom.ker_isPrime _
  symm
  refine Param.minimal (RingHom.ker P.toRingHom) (RingHom.ker Q.toRingHom) ?_ prime.height ?_
  · intro b hb
    exact specialize_zero ιR hi E (rationalPoint k δ p q) (coords v N extra p q)
      (fun j => hspec j.val) b hb
  · intro hzero
    have hj : equation k δ p q e ∈ RingHom.ker P.toRingHom := by
      apply normalized_vanishing k e ιR.toRingHom hi (point k α β δ a)
        (relation k α β δ a) p q hd he hw
      · unfold relation
        exact project_relation _ _ _
      · intro i h
        exact adjust_orthogonal _ _ _
    rw [hzero, Ideal.mem_bot] at hj
    exact hsq (hj.symm ▸ dvd_zero _)

end Schubert.Slice
