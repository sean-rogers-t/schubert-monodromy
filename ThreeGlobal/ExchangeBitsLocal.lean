module

public import ThreeGlobal.ExchangeClosureIndex

/-!
# Binary choice of orientation in a subset action
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Wreath

open Equiv Letters Finset
open scoped Classical

variable {G Q H Ω Ψ I J Λ : Type} [Group G] [Group Q] [Group H]
  {π : G →* Perm Ω} {ρ : H →* Perm Ψ} {q : Q →* Perm I}
  {z : Ω → Ω → ℕ} {w : I → I → ℕ} {xs : List (ℕ × ℕ)}
  {B C : Type} {j : ℕ} {e : Ω ≃ I × Subsets Λ j}

/-- Two isometries have the same coordinates precisely if a single
group element carries the output of one to the output of the other
at every point. The index set consists of the ambiguous parents. -/
structure Coordinates (π : G →* Perm Ω) (z : Ω → Ω → ℕ)
    (b : Isometries z → B → Bool) : Prop where
  onto : Function.Surjective b
  fibers : ∀ p q, b p = b q ↔ ∃ g, ∀ x, π g (p.val x) = q.val x

namespace Coordinates

open Isometries Johnson

theorem mirror_action [Fintype Λ] [DecidableEq Λ] (bal : 2*j = Fintype.card Λ)
    (p : Perm Λ) : mirror bal * subsetAction Λ j p = subsetAction Λ j p * mirror bal := by
  apply Perm.ext
  intro x
  apply Subtype.ext
  ext i
  obtain ⟨t,rfl⟩ := p.surjective i
  change p t ∈ (subsetAction Λ j p x).valᶜ ↔ p t ∈ (subsetAction Λ j p (mirror bal x)).val
  exact mem_compl.trans ((not_congr (tracks_subsetAction Λ j p x t)).trans
    (mem_compl.symm.trans (tracks_subsetAction Λ j p (mirror bal x) t).symm))

theorem acts [Fintype Λ] [DecidableEq Λ] (bal : 2*j = Fintype.card Λ)
    (g p : Perm Λ) :
    subsetAction Λ j g * (reversed bal p).val = (reversed bal (g*p)).val := by
  change _ * (mirror bal * _) = mirror bal * _
  rw [← mul_assoc,← mirror_action,mul_assoc,map_mul]

theorem subset_coordinates [Fintype Λ] [DecidableEq Λ]
    (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ) :
    ∃ B : Type, Finite B ∧ Nat.card B = (if mirrorLevel (Fintype.card Λ) j then 1 else 0) ∧
      ∃ b : Isometries (@Johnson.dist Λ _ j) → B → Bool,
        Coordinates (subsetAction Λ j) Johnson.dist b := by
  split_ifs with h
  · let P := @Johnson.dist Λ _ j
    let b (p : Isometries P) (_ : Unit) : Bool := decide (∃ r : Perm Λ, normal j r = p)
    have yes (p : Perm Λ) : b (normal j p) () = true := decide_eq_true ⟨p,rfl⟩
    have no (p : Perm Λ) : b (reversed h.2 p) () = false := decide_eq_false (by
      rintro ⟨q,e⟩
      exact normal_ne_reversed h.1 h.2 q p e)
    refine ⟨Unit,inferInstance,by simp,b,?_,?_⟩
    · intro f
      cases e : f () with
      | false => exact ⟨reversed h.2 1,funext (fun _ => (no 1).trans e.symm)⟩
      | true => exact ⟨normal j 1,funext (fun _ => (yes 1).trans e.symm)⟩
    intro p q
    constructor
    · intro eq
      have same := congrFun eq ()
      obtain ⟨a|a,rfl⟩ := (both h.1 h.2).2 p <;>
        obtain ⟨c|c,rfl⟩ := (both h.1 h.2).2 q
      · exact ⟨c*a⁻¹,fun x => DFunLike.congr_fun (show subsetAction Λ j (c*a⁻¹) *
          subsetAction Λ j a = subsetAction Λ j c by rw [map_mul,map_inv,inv_mul_cancel_right]) x⟩
      · exact (Bool.noConfusion ((yes a).symm.trans (same.trans (no c))))
      · exact (Bool.noConfusion ((no a).symm.trans (same.trans (yes c))))
      refine ⟨c*a⁻¹,fun x => ?_⟩
      have h₁ := acts h.2 (c*a⁻¹) a
      rw [inv_mul_cancel_right] at h₁
      exact DFunLike.congr_fun h₁ x
    rintro ⟨g,hg⟩
    have eq : q.val = subsetAction Λ j g * p.val := (Perm.ext hg).symm
    obtain ⟨a|a,rfl⟩ := (both h.1 h.2).2 p
    · have e : q = normal j (g*a) := Subtype.ext (eq.trans (map_mul _ g a).symm)
      rw [e]
      exact funext fun _ => (yes a).trans (yes _).symm
    have e : q = reversed h.2 (g*a) := Subtype.ext (eq.trans (acts h.2 g a))
    rw [e]
    exact funext fun _ => (no a).trans (no _).symm
  refine ⟨Empty,inferInstance,by simp,fun _ _ => true,
    fun _ => ⟨normal j 1,funext (fun u => u.elim)⟩,?_⟩
  intro p q
  obtain ⟨a,rfl⟩ := (only lo hi h).2 p
  obtain ⟨c,rfl⟩ := (only lo hi h).2 q
  refine iff_of_true rfl ⟨c*a⁻¹,fun x => ?_⟩
  change (subsetAction Λ j (c*a⁻¹) * subsetAction Λ j a) x = _
  rw [map_mul,map_inv,inv_mul_cancel_right]
  rfl

end Coordinates

end ThreePlane.Exchange.Wreath
