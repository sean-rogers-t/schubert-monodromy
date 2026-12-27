module

public import ThreeGlobal.ExchangeNumberSteps

/-!
# Strict increase with the pair number

A witness can be transported to any chosen row by transitivity.
The only inputs for comparing distances are the witnesses and
invariance.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Wreath

open Equiv Letters Finset
open scoped Classical

variable {G Q H Ω Ψ I J Λ : Type} [Group G] [Group Q] [Group H]
  {π : G →* Perm Ω} {ρ : H →* Perm Ψ} {q : Q →* Perm I}
  {z : Ω → Ω → ℕ} {w : I → I → ℕ} {xs : List (ℕ × ℕ)}
  {j : ℕ} {e : Ω ≃ I × Subsets Λ j}

variable {S : Set G} {d : Ω → Ω → ℤ}

def OrderedNumbers (π : G →* Perm Ω) (xs : List (ℕ × ℕ))
    (d : Ω → Ω → ℤ) (z : Ω → Ω → ℕ) : Prop :=
  Numbering π xs z ∧ ∀ x y u v, d x y < d u v ↔ z x y < z u v

namespace Numbering

theorem constant (a : Numbering π xs z) (inv : PreservesDistance π d)
    {x y u v : Ω} (hz : z x y = z u v) : d x y = d u v := by
  obtain ⟨g,rfl,rfl⟩ := (a.orbit x y u v).mpr hz
  exact (inv g x y).symm

theorem strict (a : Numbering π xs z) (inv : PreservesDistance π d)
    (h : Steps π d S z (offDiagonal xs)) {x y u v : Ω} (lt : z x y < z u v) :
    d x y < d u v := by
  have all (m : ℕ) (le : z x y + 1 ≤ m) :
      ∀ p q, z p q = m → d x y < d p q := by
    induction m, le using Nat.le_induction with
    | base =>
      intro p q pq
      obtain ⟨g,_,X,Y,_,_,l,r,t⟩ := h (z x y) (by have := a.bound p q; omega)
      rw [a.constant inv l.symm, a.constant inv (pq.trans r.symm)]
      exact t
    | succ n _ ih =>
      intro p q pq
      obtain ⟨g,_,X,Y,_,_,l,r,t⟩ := h n (by have := a.bound p q; omega)
      rw [a.constant inv (pq.trans r.symm)]
      exact (ih _ _ l).trans t
  exact all _ lt u v rfl

theorem ordered (a : Numbering π xs z) (inv : PreservesDistance π d)
    (h : Steps π d S z (offDiagonal xs)) : OrderedNumbers π xs d z := by
  refine ⟨a,fun x y u v => ⟨fun lt => ?_,a.strict inv h⟩⟩
  rcases lt_trichotomy (z x y) (z u v) with p|p|p
  · exact p
  · exact (lt.ne (a.constant inv p)).elim
  exact (lt.not_ge (a.strict inv h p).le).elim

theorem row (a : Numbering π xs z) (h : Steps π d S z (offDiagonal xs)) (x : Ω) :
    ∃ f : ℕ → Ω, ∀ i < offDiagonal xs, z x (f i) = i+1 := by
  have ex (i : ℕ) : ∃ y, i < offDiagonal xs → z x y = i+1 := by
    by_cases lt : i < offDiagonal xs
    · obtain ⟨g,_,X,Y,_,_,_,r,_⟩ := h i lt
      obtain ⟨k,hk⟩ := a.tower.full.transitive X x
      exact ⟨π k (π g Y),fun _ => by rw [← hk,a.invariant,r]⟩
    exact ⟨x,fun h => (lt h).elim⟩
  exact Classical.axiomOfChoice ex

end Numbering

end ThreePlane.Exchange.Wreath
