module

public import ThreeGlobal.ExchangeTriangularBound
import Mathlib.Tactic.Ring

/-!
# Excluding a shorter prefix when the long parameters differ by two

Write v = p q and w for the second entry. If the minima coincide
then 2v = (a+2)(a+1) and w = a(a+2), hence 2v − w recovers a+2.
The proved bounds leave exactly seven choices of p and four gaps.
At the unique candidate the shorter count at u = 2 is absent
from the longer block.
-/

@[expose] public section

namespace ThreePlane.Exchange.Wreath.Unordered

variable {a p q : ℕ}


private theorem bounded_candidates :
    ∀ i : Fin 7, ∀ j : Fin 4,
      let p := i.val + 2
      let q := p + 3 + j.val
      let v := p*q
      let x := 2*v - min (p.choose 2 * q.choose 2) (q.choose p)
      p+2 < x → x*(x-1) = 2*v → p = 3 ∧ q = 7 ∧ x = 7 := by
  decide +kernel

theorem no_second (hp : 2 ≤ p) (ha : p < a) (hq : p+3 ≤ q)
    (eq : p*q = (a+2).choose 2)
    (second : a*(a+2) = min (p.choose 2 * q.choose 2) (q.choose p))
    (mem : ∀ u, 1 ≤ u → u ≤ p → ∃ v, 1 ≤ v ∧ v ≤ a ∧
      p.choose u * q.choose u = a.choose v * (a+2).choose v) : False := by
  have size : (a+2)*(a+1) = 2*(p*q) := by
    rw [eq,mul_comm 2,Nat.choose_succ_right_eq,Nat.choose_one_right]
    rfl
  have gap : 2*(p*q) = a*(a+2)+(a+2) := by rw [← size]; ring
  obtain ⟨small,close⟩ := second_bounds hp hq (by rw [← second,gap]; omega)
  have candidates := bounded_candidates ⟨p-2,by omega⟩ ⟨q-(p+3),by omega⟩
  dsimp only at candidates
  rw [show p-2+2 = p by omega,show p+3+(q-(p+3)) = q by omega,← second,
    show 2*(p*q)-a*(a+2) = a+2 by omega] at candidates
  obtain ⟨rfl,rfl,x⟩ := candidates (by omega) size
  have ea : a = 5 := by omega
  subst a
  obtain ⟨v,lo,hi,ev⟩ := mem 2 (by decide) (by decide)
  have absent : ∀ i : Fin 5, (5).choose (i.val+1) * (7).choose (i.val+1) ≠ 63 := by
    decide +kernel
  apply absent ⟨v-1,by omega⟩
  dsimp only
  rw [show v-1+1 = v by omega]
  exact ev.symm

end ThreePlane.Exchange.Wreath.Unordered
