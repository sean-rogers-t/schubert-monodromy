module

public import ThreeGlobal.ExchangeDistinctDerivative
public import ThreeGlobal.ExchangeDistinctDivisor

/-!
# Counting distinct roots of univariate certificates

In characteristic zero, differentiation lowers the multiplicity of every
root by exactly one. The common divisor with the derivative therefore
records all extra copies of the roots. Its degree measures how much to
subtract, without extracting a squarefree quotient or factoring.
-/

@[expose] public section
namespace ThreePlane.Compute.Code

open Polynomial
variable {T : Type} [DecidableEq T]

/-- The input may have repeated roots and need not be monic. -/
def rootCount (h : Uni T) : ℕ := deg h - deg (meet h (diffU h))

private theorem root_copies {E : Type} [Field E] [CharZero E] [DecidableEq E]
    {p g : E[X]} (hp : p ≠ 0) (hg : g ≠ 0)
    (h : ∀ s : E[X], s ∣ g ↔ s ∣ p ∧ s ∣ derivative p) :
    p.roots = g.roots + p.roots.toFinset.val := by
  apply Multiset.ext.mpr
  intro z
  rw [Multiset.count_add,Multiset.toFinset_val,Multiset.count_dedup,
    count_roots,count_roots]
  obtain ⟨g₁,g₂⟩ := (h g).mp dvd_rfl
  by_cases hx : p.IsRoot z
  · rw [ite_eq_left ((mem_roots hp).mpr hx)]
    have pos := (rootMultiplicity_pos hp).mpr hx
    have hd : derivative p ≠ 0 := by
      intro bad
      have eq := eq_C_of_derivative_eq_zero bad
      have ev := IsRoot.def.mp hx
      rw [eq,eval_C] at ev
      exact hp (eq.trans (by rw [ev,map_zero]))
    have copies : rootMultiplicity z g = rootMultiplicity z p - 1 := by
      apply le_antisymm
      · exact (rootMultiplicity_le_rootMultiplicity_of_dvd hd g₂ z).trans_eq
          (derivative_rootMultiplicity_of_root hx)
      rw [le_rootMultiplicity_iff hg,h,← le_rootMultiplicity_iff hp,
        ← le_rootMultiplicity_iff hd,derivative_rootMultiplicity_of_root hx]
      exact ⟨Nat.sub_le ..,le_rfl⟩
    omega
  rw [ite_eq_right (mt (mem_roots hp).mp hx),rootMultiplicity_eq_zero hx]
  have le := rootMultiplicity_le_rootMultiplicity_of_dvd hp g₁ z
  rw [rootMultiplicity_eq_zero hx] at le
  omega

private theorem roots_eq (E : Type) [Field E] [Algebra (Base T) E] [DecidableEq E]
    (h : Uni T) (nz : readU h ≠ 0) :
    {z : E | aeval z (readU h) = 0} = ↑((readU h).aroots E).toFinset := by
  ext z
  simp [nz]

theorem roots_finite (E : Type) [Field E] [Algebra (Base T) E]
    (h : Uni T) (nz : readU h ≠ 0) :
    {z : E | aeval z (readU h) = 0}.Finite := by
  classical
  rw [roots_eq E h nz]
  exact Finset.finite_toSet _

theorem rootCount_eq (E : Type) [Field E] [IsAlgClosed E] [CharZero E]
    [Algebra (Base T) E] (h : Uni T) (nz : readU h ≠ 0) :
    rootCount h = Nat.card {z : E // aeval z (readU h) = 0} := by
  classical
  let g := meet h (diffU h)
  let f := algebraMap (Base T) E
  have hn : (readU h).map f ≠ 0 := (Polynomial.map_ne_zero_iff f.injective).mpr nz
  have gn : (readU g).map f ≠ 0 :=
    (Polynomial.map_ne_zero_iff f.injective).mpr (meet_ne nz _)
  have copies : (readU h).aroots E =
      (readU g).aroots E + ((readU h).aroots E).toFinset.val := by
    refine root_copies hn gn (fun s => ?_)
    rw [derivative_map,← read_diffU]
    exact dvd_meet s h _
  have sum := congrArg Multiset.card copies
  rw [Multiset.card_add,IsAlgClosed.card_aroots_eq_natDegree,
    IsAlgClosed.card_aroots_eq_natDegree,Finset.card_val] at sum
  change rootCount h = Nat.card ↥{z : E | aeval z (readU h) = 0}
  rw [roots_eq E h nz,Finset.coe_sort_coe,Nat.card_eq_fintype_card,Fintype.card_coe,
    rootCount,deg_eq,deg_eq]
  change (readU h).natDegree - (readU g).natDegree = _
  omega

end ThreePlane.Compute.Code