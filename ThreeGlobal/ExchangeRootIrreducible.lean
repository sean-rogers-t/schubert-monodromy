module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Degree.Units

/-! A transitive set of distinct roots of full size forces irreducibility. -/

@[expose] public section
namespace ThreePlane.Compute.Resolvent

open Polynomial

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private theorem unit_of_constant {p : F[X]} (nz : p ≠ 0) (h : p.natDegree = 0) :
    IsUnit p := by
  have eq := eq_C_of_natDegree_eq_zero h
  have c : p.coeff 0 ≠ 0 := fun bad => nz (eq.trans (by rw [bad,map_zero]))
  rw [eq]
  exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr c)

/-- A root belongs to one factor of any factorization. Transitivity
puts all roots in the same factor, consuming the entire degree. The
cardinality hypothesis supplies that first root in any extension field. -/
theorem irreducible_of_transitive (P : F[X]) (pos : 0 < P.natDegree)
    (card : Nat.card {z : E // aeval z P = 0} = P.natDegree)
    (trans : ∀ z w : {z : E // aeval z P = 0}, ∃ g : E ≃ₐ[F] E, g z.val = w.val) :
    Irreducible P := by
  obtain ⟨z⟩ := (Nat.card_pos_iff.mp (pos.trans_eq card.symm)).1
  have large (p : F[X]) (nz : p ≠ 0) (hit : aeval z.val p = 0) :
      P.natDegree ≤ p.natDegree := by
    have incl : {u : E | aeval u P = 0} ⊆ p.rootSet E := by
      intro u hu
      obtain ⟨g,hg⟩ := trans z ⟨u,hu⟩
      change g z.val = u at hg
      refine mem_rootSet'.mpr ⟨(Polynomial.map_ne_zero_iff (algebraMap F E).injective).mpr nz,?_⟩
      rw [← hg,aeval_algHom_apply,hit,map_zero]
    change Nat.card ↥{u : E | aeval u P = 0} = P.natDegree at card
    rw [Nat.card_coe_set_eq] at card
    exact card.symm.le.trans ((Set.ncard_le_ncard incl (p.rootSet_finite E)).trans
      (p.ncard_rootSet_le E))
  refine ⟨not_isUnit_of_natDegree_pos P pos,?_⟩
  intro a b eq
  have nz : a * b ≠ 0 := by
    intro bad
    rw [eq,bad,natDegree_zero] at pos
    exact pos.false
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp nz
  have degree := congrArg natDegree eq
  rw [natDegree_mul ha hb] at degree
  have vanishes : aeval z.val a * aeval z.val b = 0 := by
    rw [← _root_.map_mul,← eq]
    exact z.property
  rcases mul_eq_zero.mp vanishes with left|right
  · have := large a ha left
    exact Or.inr (unit_of_constant hb (by omega))
  have := large b hb right
  exact Or.inl (unit_of_constant ha (by omega))

end ThreePlane.Compute.Resolvent
