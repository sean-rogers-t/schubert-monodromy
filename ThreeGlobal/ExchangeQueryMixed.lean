module

public import ThreeGlobal.ExchangeClosureLayer

/-!
# Lifting triples over more than one parent

Each parent then sees at most two marks. The exchange count suffices
to match them by a letter permutation in the corresponding fiber.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters Finset
open scoped Classical

variable {G Q Ω I Λ : Type} [Group G] [Group Q] [Fintype Λ]
  {π : G →* Perm Ω} {q : Q →* Perm I} {w : I → I → ℕ}
  {j : ℕ} {e : Ω ≃ I × Subsets Λ j}

private theorem match_pair (u v : Isometries (stepNumber e w)) (p r : Isometries w)
    (hu : ∀ x, (e (u.val x)).1 = p.val (e x).1)
    (hv : ∀ x, (e (v.val x)).1 = r.val (e x).1)
    (i : I) (x y : Ω) : ∃ t : Perm Λ,
      ((e (u.val x)).1 = i → subsetAction Λ j t (e (u.val x)).2 = (e (v.val x)).2) ∧
      ((e (u.val y)).1 = i → subsetAction Λ j t (e (u.val y)).2 = (e (v.val y)).2) := by
  by_cases hx : (e (u.val x)).1 = i
  · by_cases hy : (e (u.val y)).1 = i
    · have xy := hx.trans hy.symm
      have base := p.val.injective ((hu x).symm.trans (xy.trans (hu y)))
      have target : (e (v.val x)).1 = (e (v.val y)).1 := by rw [hv,hv,base]
      have eq := (u.prop x y).trans (v.prop x y).symm
      rw [stepNumber,ite_eq_left xy,stepNumber,ite_eq_left target,exchanges,exchanges] at eq
      have size (a b : Subsets Λ j) : (a.val ∩ b.val).card ≤ j :=
        (card_le_card inter_subset_left).trans_eq a.prop
      have a := size (e (u.val x)).2 (e (u.val y)).2
      have b := size (e (v.val x)).2 (e (v.val y)).2
      rw [card_sdiff,card_sdiff,(e (u.val x)).2.prop,(e (v.val x)).2.prop,
        inter_comm (e (u.val y)).2.val,inter_comm (e (v.val y)).2.val] at eq
      obtain ⟨t,tx,ty⟩ := (subset_pair_iff (e (u.val x)).2 (e (u.val y)).2
        (e (v.val x)).2 (e (v.val y)).2).mpr (by omega)
      exact ⟨t,fun _ => tx,fun _ => ty⟩
    obtain ⟨t,tx⟩ := subset_transitive (e (u.val x)).2 (e (v.val x)).2
    exact ⟨t,fun _ => tx,fun h => (hy h).elim⟩
  obtain ⟨t,ty⟩ := subset_transitive (e (u.val y)).2 (e (v.val y)).2
  exact ⟨t,fun h => (hx h).elim,fun _ => ty⟩

theorem Exact.mixed_triple (s : Exact π q (subsetAction Λ j) e ⊥)
    (u v : Isometries (stepNumber e w)) (p r : Isometries w)
    (hu : ∀ x, (e (u.val x)).1 = p.val (e x).1)
    (hv : ∀ x, (e (v.val x)).1 = r.val (e x).1)
    (x y z : Ω) (mixed : ¬ ((e x).1 = (e y).1 ∧ (e x).1 = (e z).1))
    (base : ∃ δ, q δ (p.val (e x).1) = r.val (e x).1 ∧
      q δ (p.val (e y).1) = r.val (e y).1 ∧ q δ (p.val (e z).1) = r.val (e z).1) :
    ∃ g, π g (u.val x) = v.val x ∧ π g (u.val y) = v.val y ∧ π g (u.val z) = v.val z := by
  obtain ⟨δ,dx,dy,dz⟩ := base
  let mark (i : I) (t : Perm Λ) (a : Ω) := (e (u.val a)).1 = i →
    subsetAction Λ j t (e (u.val a)).2 = (e (v.val a)).2
  have per_parent (i : I) : ∃ t, mark i t x ∧ mark i t y ∧ mark i t z := by
    have pair := match_pair u v p r hu hv i
    by_cases hx : (e (u.val x)).1 = i
    · by_cases hy : (e (u.val y)).1 = i
      · obtain ⟨t,tx,ty⟩ := pair x y
        refine ⟨t,tx,ty,fun hz => (mixed ?_).elim⟩
        rw [hu] at hx hy hz
        exact ⟨p.val.injective (hx.trans hy.symm),p.val.injective (hx.trans hz.symm)⟩
      obtain ⟨t,tx,tz⟩ := pair x z
      exact ⟨t,tx,fun h => (hy h).elim,tz⟩
    obtain ⟨t,ty,tz⟩ := pair y z
    exact ⟨t,fun h => (hx h).elim,ty,tz⟩
  choose t ht using per_parent
  obtain ⟨g,hg⟩ := s.backward δ t (constant_bot _)
  have send (a : Ω) (d : q δ (p.val (e a).1) = r.val (e a).1)
      (m : ∀ i, mark i (t i) a) : π g (u.val a) = v.val a := by
    apply e.injective
    rw [hg.apply]
    exact Prod.ext (by rw [hu,hv,d]) (m _ rfl)
  exact ⟨g,send x dx (fun i => (ht i).1),send y dy (fun i => (ht i).2.1),
    send z dz (fun i => (ht i).2.2)⟩

end ThreePlane.Exchange.Wreath
