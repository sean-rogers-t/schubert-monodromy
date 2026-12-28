import ThreeGlobal.ExchangeCompressed
open ThreePlane.Compute ThreePlane.Compute.QF ThreePlane.Compute.QF.Compact
open Polynomial

namespace PairCompact
variable {E T σ : Type} [Field E] (x : T → E) (y : σ → E)

def ext (u : E) (t : Option σ) : E := t.elim u y

theorem lifted (u : E) (f : Term T σ) :
    Term.eval x (ext y u) (DNF.liftVar f) = Term.eval x y f := by
  induction f <;> simp_all [DNF.liftVar,ext,Term.eval]

theorem nonconstant (f : Polynomial E) (hf : f ≠ 0) :
    0 < (X*f-1).natDegree := by
  by_contra! h
  have eq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
  have mul : X * f = 0 := by
    have hz : X * f - 1 = 0 - 1 := eq.trans (by simp)
    exact sub_left_injective hz
  exact (mul_ne_zero X_ne_zero hf) mul

theorem pointwise [IsAlgClosed E] (b : Block T σ) :
    (∃ u, ∀ f ∈ equations b, Term.eval x (ext y u) f = 0) ↔ Good x y b := by
  obtain ⟨l,ls⟩ := b
  by_cases h : ls = []
  · simp [equations,h,lifted,Good]
  simp only [equations,List.isEmpty_iff,h,↓reduceIte,List.forall_mem_cons,
    List.forall_mem_map,Term.eval_sub,Term.eval_one,Term.eval_mul,Term.eval_var,
    eval_product,lifted,Good,← tests_ne]
  change (∃ u, u * (tests x y ls).eval u - 1 = 0 ∧ _) ↔ _
  constructor
  · rintro ⟨u,eq,hl⟩
    refine ⟨hl,fun hx => ?_⟩
    simp [hx] at eq
  rintro ⟨h1,h2⟩
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_aeval_eq_zero E (X * tests x y ls - 1)
    (natDegree_pos_iff_degree_pos.mp (nonconstant _ h2)).ne'
  exact ⟨u,by simpa using hu,h1⟩
end PairCompact
#print axioms PairCompact.pointwise
