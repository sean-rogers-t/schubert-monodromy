module

public import Schubert.HeightOneFrames

@[expose] public section

/-! # Characterization of all points in codimension at most one

The upper bound uses flat extension from the stalk. Conversely, for
a nongeneric point choose a separating equation on the local parameter
family. The principal cut it gives cannot be a strict intermediate
point, hence maps to the prescribed point.
-/

namespace Schubert.Relative
open CategoryTheory AlgebraicGeometry Global FrameMap Intrinsic
open Elimination FrameInputs IsLocalRing ThreePoints
universe u
variable (k : Type u) [Field k] {α β ι : Type u}
    [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

/-- The quantifier on frames is existential over extension fields.
A particular basis over the residue field can have many relations. -/
theorem coheight_iff_principal (hk : 0 < Fintype.card α) (b : Base k α β a) :
    Order.coheight b ≤ 1 ↔
      ∃ (K : Type u) (_ : Field K) (_ : Algebra k K)
        (y : Target K α β (fun i => Fintype.card β - a i))
        (inj : ∀ i, Function.Injective (frame y i)),
        Principal k (tEquiv (a := a) y) ∧ input k (a := a) (inputPoints y inj) (closedPoint K) = b := by
  constructor
  · intro hb
    obtain ⟨A,_,_,_,x,g,hb',family,⟨F,_,_,f,inj,ind⟩,cut⟩ := local_family k hk b
    subst b
    let η : PrimeSpectrum A := Spec.map (CommRingCat.ofHom f.toRingHom) (closedPoint F)
    by_cases e : g η = g (closedPoint A)
    · obtain ⟨y,j,he,hm⟩ := family F f
      refine ⟨F,inferInstance,inferInstance,y,j,he.symm ▸ principal_independent ind,?_⟩
      rw [← hm]
      exact e
    obtain ⟨r,_,hr,avoid⟩ := separate g η _ (generalizes f inj _) e
    obtain ⟨L,_,_,φ,zero,hp⟩ := cut r hr
    obtain ⟨y,j,he,hm⟩ := family L φ
    refine ⟨L,inferInstance,inferInstance,y,j,he.symm ▸ hp,?_⟩
    rw [← hm]
    let q : PrimeSpectrum A := Spec.map (CommRingCat.ofHom φ.toRingHom) (closedPoint L)
    have hq : r ∈ q.asIdeal := by
      change φ r ∈ (closedPoint L).asIdeal
      rw [zero]
      exact Ideal.zero_mem _
    change g q = _
    by_contra neq
    have two := coheight_of_chain ((generalizes f inj q).map g.continuous)
      ((specializes_closedPoint q).map g.continuous) (avoid q hq).symm neq
    exact (show ¬ (2 : ℕ∞) ≤ 1 from by norm_num) (two.trans hb)
  · rintro ⟨K,_,_,y,inj,hy,rfl⟩
    exact principal_coheight k (a := a) y inj hy

end Schubert.Relative
