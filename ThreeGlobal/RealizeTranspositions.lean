module

public import ThreeGlobal.ExchangeWreathSlices
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# A permutation quotient cannot kill an odd permutation

An equality between intersecting transpositions identifies all
transpositions by conjugacy on ordered triples. Otherwise an element of
the kernel is either the identity or a double swap on four letters.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open Equiv

variable {Λ A : Type} [Group A] [DecidableEq Λ] {p : Perm Λ →* A}
  {a b c x y z : Λ}

private theorem triple_move (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ∃ q : Perm Λ, q a = x ∧ q b = y ∧ q c = z := by
  let f := swap a x
  have fa : f a = x := swap_apply_left _ _
  have fb : x ≠ f b := fun h => ab (f.injective (fa.trans h))
  let g := swap (f b) y * f
  have ga : g a = x := by
    unfold g
    rw [Perm.mul_apply,fa,swap_apply_of_ne_of_ne fb xy]
  have gb : g b = y := swap_apply_left _ _
  have xa : x ≠ g c := fun h => ac (g.injective (ga.trans h))
  have ya : y ≠ g c := fun h => bc (g.injective (gb.trans h))
  exact ⟨swap (g c) z * g,
    by rw [Perm.mul_apply,ga,swap_apply_of_ne_of_ne xa xz],
    by rw [Perm.mul_apply,gb,swap_apply_of_ne_of_ne ya yz],swap_apply_left _ _⟩

theorem conjugate_swap_eq (p : Perm Λ →* A) (q : Perm Λ)
    (h : p (swap a b) = p (swap x y)) : p (swap (q a) (q b)) = p (swap (q x) (q y)) := by
  apply mul_right_cancel (b := p q)
  rw [← map_mul,← map_mul,← mul_swap_eq_swap_mul,← mul_swap_eq_swap_mul,map_mul,map_mul,h]

theorem all_swaps_eq_of_incident (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (h : p (swap a b) = p (swap a c)) (x y : Λ) (xy : x ≠ y) :
    p (swap x y) = p (swap a b) := by
  have star {u v w : Λ} (uv : u ≠ v) (uw : u ≠ w) : p (swap u v) = p (swap u w) := by
    by_cases vw : v = w
    · rw [vw]
    obtain ⟨q,ha,hb,hc⟩ := triple_move ab ac bc uv uw vw
    simpa only [ha,hb,hc] using conjugate_swap_eq p q h
  by_cases xa : x = a
  · subst x
    exact star xy ab
  rw [star xy xa,swap_comm x a]
  exact star (Ne.symm xa) ab

variable [Fintype Λ]

theorem kernel_even_of_incident [Nontrivial A] (onto : Function.Surjective p)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (h : p (swap a b) = p (swap a c))
    {q : Perm Λ} (ker : p q = 1) : Perm.sign q = 1 := by
  let t := p (swap a b)
  have sq : t*t = 1 := by
    unfold t
    rw [← map_mul,swap_mul_self,map_one]
  have classify (u : Perm Λ) :
      (Perm.sign u = 1 ∧ p u = 1) ∨ (Perm.sign u = -1 ∧ p u = t) := by
    induction u using Perm.swap_induction_on with
    | one => exact .inl ⟨map_one _,map_one _⟩
    | swap_mul u x y ne ih =>
      rw [map_mul,map_mul,Perm.sign_swap ne,all_swaps_eq_of_incident ab ac bc h x y ne]
      rcases ih with ⟨r,s⟩|⟨r,s⟩
      · exact .inr ⟨by rw [r,mul_one],by rw [s,mul_one]⟩
      exact .inl ⟨by rw [r,neg_mul_neg,one_mul],by rw [s]; exact sq⟩
  rcases classify q with ok|bad
  · exact ok.1
  have trivial : t = 1 := bad.2.symm.trans ker
  obtain ⟨v,ne⟩ := exists_ne (1 : A)
  obtain ⟨v,rfl⟩ := onto v
  exact (ne ((classify v).elim And.right (fun t => t.2.trans trivial))).elim

end ThreePlane.Exchange.Realize
