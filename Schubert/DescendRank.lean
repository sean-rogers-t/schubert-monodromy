module

public import Schubert.GlobalPlane

@[expose] public section

/-! # Descent of the rank of a projective module along an inclusion

The rank function is locally constant and the map on prime spectra has
dense image. No flatness or integrality of the ring extension is needed.
-/

noncomputable section
namespace Schubert.Global
open Module Descent TensorProduct

/-- Rank descends along an injective scalar map for a finite projective module. -/
theorem rank_descends {S R V W : Type*} [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup V] [Module S V] [Module.Finite S V] [Module.Projective S V]
    [AddCommGroup W] [Module R W] {n : ℕ}
    (inj : Function.Injective (algebraMap S R)) (e : W ≃ₗ[R] R ⊗[S] V)
    (h : ∀ p, Module.rankAtStalk (R:=R) W p = n) :
    ∀ q, Module.rankAtStalk (R:=S) V q = n := by
  have := Module.finitePresentation_of_projective S V
  have dense : DenseRange (PrimeSpectrum.comap (algebraMap S R)) :=
    (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp inj]
      exact bot_le)
  intro q
  apply dense.induction_on (p:=fun x => Module.rankAtStalk (R:=S) V x = n) q
    (Module.isLocallyConstant_rankAtStalk.isClosed_fiber n)
  intro p
  have hp := h p
  rw [Module.rankAtStalk_eq_of_equiv e, Module.rankAtStalk_baseChange] at hp
  exact hp

/-- A finite projective quotient over a subring has the required rank
if its extension is the quotient of the specified Grassmannian point. -/
theorem descend_rank {R α β : Type*} [CommRing R] [Fintype α] [Fintype β] {n : ℕ}
    (S : Subring R) (P₀ : Submodule S ((α → S) × (β → S)))
    [Module.Finite S (((α → S) × (β → S)) ⧸ P₀)]
    [Module.Projective S (((α → S) × (β → S)) ⧸ P₀)]
    (P : Plane R α β n) (h : Extends S.subtype P₀ P.toSubmodule) :
    ∀ p, Module.rankAtStalk (R:=S) (((α → S) × (β → S)) ⧸ P₀) p = n := by
  classical
  let : Algebra S R := S.subtype.toAlgebra
  exact rank_descends (S:=S) (R:=R) S.subtype_injective
    ((Submodule.quotEquivOfEq _ _ h.symm).trans (ambientQuotient R P₀)) P.rankAtStalk_eq

end Schubert.Global
