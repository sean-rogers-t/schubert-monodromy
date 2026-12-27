module

public import ThreeGlobal.ExchangeNumberBase

/-!
# The numbers separate ordered-pair orbits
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

theorem step_le_iff (h : Numbering q xs w) (e : Ω ≃ I × Subsets Λ j)
    (x y : Ω) : stepNumber e w x y ≤ j ↔ (e x).1 = (e y).1 := by
  have zero := h.zero (e x).1 (e y).1
  have := exchanges_le e x y
  rw [stepNumber]
  split_ifs with eq
  · exact iff_of_true (exchanges_le _ _ _) eq
  have nz := mt zero.mp eq
  exact iff_of_false (by omega) eq

namespace Numbering

theorem orbit (a : Numbering π xs z) (x y u v : Ω) :
    PairOrbit π x y u v ↔ z x y = z u v := by
  induction a with
  | point one =>
    obtain ⟨t,h⟩ := one
    exact iff_of_true ⟨1, by rw [map_one]; exact (h x).trans (h u).symm,
      by rw [map_one]; exact (h y).trans (h v).symm⟩ rfl
  | @layer _ _ _ _ _ _ _ _ _ π q k e ys w prev lo hi s ih =>
    have inv := s.transport.projects.pull (invariant_bot _)
    have preserve : PairOrbit π x y u v → ((e x).1 = (e y).1 ↔ (e u).1 = (e v).1) := by
      rintro ⟨g,rfl,rfl⟩
      exact (inv g x y).symm
    have keep : stepNumber e w x y = stepNumber e w u v →
        ((e x).1 = (e y).1 ↔ (e u).1 = (e v).1) := by
      intro h
      rw [← step_le_iff prev,← step_le_iff prev,h]
    by_cases h : (e x).1 = (e y).1 ↔ (e u).1 = (e v).1
    · by_cases xy : (e x).1 = (e y).1
      · rw [stepNumber,stepNumber,ite_eq_left xy,ite_eq_left (h.mp xy)]
        exact s.exchange_iff prev.tower.full.transitive xy (h.mp xy)
      rw [stepNumber,stepNumber,ite_eq_right xy,ite_eq_right (mt h.mpr xy),
        Nat.add_left_cancel_iff,s.projected_orbit xy,ih]
    exact iff_of_false (mt preserve h) (mt keep h)

theorem invariant (a : Numbering π xs z) (g x y) : z (π g x) (π g y) = z x y :=
  ((a.orbit x y _ _).mp ⟨g,rfl,rfl⟩).symm

theorem transfer (a : Numbering π xs z) {f : Ω ≃ Ψ} (s : SameAction π ρ f) :
    Numbering ρ xs (fun x y => z (f.symm x) (f.symm y)) := by
  cases a with
  | point one =>
    obtain ⟨X,h⟩ := one
    refine .point ⟨f X,fun Y => ?_⟩
    obtain ⟨Y,rfl⟩ := f.surjective Y
    exact congrArg f (h Y)
  | layer prev lo hi stage => exact .layer prev lo hi (stage.pullback s.symm)

end Numbering

end ThreePlane.Exchange.Wreath
