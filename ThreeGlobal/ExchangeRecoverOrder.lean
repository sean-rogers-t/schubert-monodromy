module

public import ThreeGlobal.ExchangeRecoverClassify
import Mathlib.Data.Fintype.Perm

/-!
# Order of the permutation image

The acting groups may be infinite, and need not act faithfully.
Distinct coordinate choices in a full layer correspond to a
permutation of the base in its actual image and an independent
permutation of the letters at every base point.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters

variable {G Q Ω I Λ Y : Type} [Group G] [Group Q]
  {π : G →* Perm Ω} {q : Q →* Perm I} {α : Perm Λ →* Perm Y}
  {e : Ω ≃ I × Y} {xs : List (ℕ × ℕ)}

def imageOrder (π : G →* Perm Ω) := Nat.card π.range

theorem Exact.image_coordinates [Nonempty Y] (s : Exact π q α e ⊥)
    (faith : Function.Injective α) :
    Nonempty (((I → Perm Λ) × q.range) ≃ π.range) := by
  have lift (p : (I → Perm Λ) × q.range) :
      ∃ g, ∀ i y, e (π g (e.symm (i,y))) = (p.2.val i,α (p.1 i) y) := by
    obtain ⟨δ,hδ⟩ := q.rangeRestrict_surjective p.2
    obtain ⟨g,hg⟩ := s.backward δ p.1 (constant_bot _)
    refine ⟨g,fun i y => ?_⟩
    rw [← hδ]
    exact hg i y
  choose g hg using lift
  let f (p) := π.rangeRestrict (g p)
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · intro p r eq
    have same (i : I) (y : Y) : (p.2.val i,α (p.1 i) y) = (r.2.val i,α (r.1 i) y) := by
      rw [← hg,← hg]
      exact congrArg (fun u : π.range => e (u.val (e.symm (i,y)))) eq
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact Prod.ext (funext fun i => faith (Perm.ext fun z => (Prod.mk.inj (same i z)).2))
      (Subtype.ext (Perm.ext fun i => (Prod.mk.inj (same i y)).1))
  intro u
  obtain ⟨k,rfl⟩ := π.rangeRestrict_surjective u
  obtain ⟨δ,σ,_,hk⟩ := s.forward k
  let p := (σ,q.rangeRestrict δ)
  refine ⟨p,Subtype.ext (Perm.ext fun x => e.injective ?_)⟩
  obtain ⟨⟨i,y⟩,rfl⟩ := e.symm.surjective x
  exact (hg p i y).trans (hk i y).symm

theorem Exact.imageOrder [Fintype I] [Fintype Λ] [Nonempty Y] (s : Exact π q α e ⊥)
    (faith : Function.Injective α) :
    Wreath.imageOrder π = (Fintype.card Λ).factorial ^ Nat.card I * Wreath.imageOrder q := by
  classical
  obtain ⟨c⟩ := s.image_coordinates faith
  rw [Wreath.imageOrder,← Nat.card_congr c,Nat.card_prod,Nat.card_fun,
    Nat.card_eq_fintype_card (α := Perm Λ),Fintype.card_perm,Wreath.imageOrder]

def towerOrder : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (N,_) :: xs => N.factorial ^ towerDegree xs * towerOrder xs

theorem Tower.order (t : Tower π xs) : imageOrder π = towerOrder xs := by
  induction t with
  | @point G Ω _ π one =>
    obtain ⟨x,hx⟩ := one
    change Nat.card π.range = 1
    exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun p q =>
      Subtype.ext (Perm.ext fun y => (hx _).trans (hx _).symm)⟩,⟨1⟩⟩
  | layer prev lo hi stage ih =>
    have := subset_nontrivial lo hi
    rw [stage.imageOrder (subsetAction_injective lo (by omega)),prev.degree,ih,towerOrder]

theorem towerOrder_pos (xs : List (ℕ × ℕ)) : 0 < towerOrder xs := by
  induction xs with
  | nil => exact Nat.one_pos
  | cons k xs ih =>
    obtain ⟨N,j⟩ := k
    rw [towerOrder]
    exact Nat.mul_pos (pow_pos (Nat.factorial_pos _) _) ih

end ThreePlane.Exchange.Wreath
