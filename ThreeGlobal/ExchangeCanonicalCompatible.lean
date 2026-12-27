module

public import ThreeGlobal.ExchangeCanonicalFull

/-!
# Which permutation images agree with an ordered pair table?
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

variable {Γ X Y : Type} {h : H →* Perm J} {a : I ≃ J}
  {ys : List (ℕ × ℕ)} {v : J → J → ℕ}

/-- Every possible full image in the prescribed geometric ordering.
The labels of the solutions are fixed. -/
def compatible (d : Ω → Ω → ℤ) : Set (Subgroup (Perm Ω)) :=
  {U | ∃ ys w, OrderedNumbers U.subtype ys d w}

variable {d : Ω → Ω → ℤ}

theorem OrderedNumbers.compatible_eq (a : OrderedNumbers π xs d z) :
    compatible d = pairConjugates π := by
  rw [a.1.conjugates]
  ext U
  constructor
  · rintro ⟨ys,w,h⟩
    exact ⟨ys,(a.label h).symm ▸ h.1⟩
  rintro ⟨ys,h⟩
  exact ⟨ys,z,h,a.2⟩

theorem OrderedNumbers.compatible_count (a : OrderedNumbers π xs d z) :
    (compatible d).ncard = 2 ^ (mirrorCount xs - mirrorLayers xs) := by
  rw [a.compatible_eq,a.1.tower.conjugates]

theorem OrderedNumbers.transport {d' : Ψ → Ψ → ℤ} {f : Ω ≃ Ψ}
    (a : OrderedNumbers π xs d z) (h : SameAction π ρ f)
    (eq : ∀ x y, d' x y = d (f.symm x) (f.symm y)) :
    OrderedNumbers ρ xs d' (fun x y => z (f.symm x) (f.symm y)) :=
  ⟨a.1.transfer h,fun x y u v => by rw [eq,eq,a.2]⟩

/-- All possible choices of a conjugating bijection preserve the
ordered labels. The theorem allows arbitrary acting groups. -/
theorem OrderedNumbers.identify {d' : Ψ → Ψ → ℤ} {z' : Ψ → Ψ → ℕ}
    (a : OrderedNumbers π xs d z) (b : OrderedNumbers ρ ys d' z')
    {f : Ω ≃ Ψ} (h : SameAction π ρ f) (x y u v : Ω) :
    d x y < d u v ↔ d' (f x) (f y) < d' (f u) (f v) := by
  rw [a.2,b.2,a.1.identify b.1 h,a.1.identify b.1 h]

/-- Given the tower, a free relabeling of the action preserving the
pair table always yields a compatible permutation image, and every
such image arises this way. -/
theorem OrderedNumbers.mem_compatible (a : OrderedNumbers π xs d z)
    (U : Subgroup (Perm Ω)) :
    U ∈ compatible d ↔ ∃ f : Perm Ω, (∀ x y, d (f x) (f y) = d x y) ∧
      SameAction π U.subtype f := by
  rw [a.compatible_eq]
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨f.val,fun x y => (a.eq _ _ _ _).mpr ((a.1.mem_pairClosure _).mp f.prop _ _),
      (same_map _).mpr ?_⟩
    rw [Subgroup.range_subtype]
    exact hf
  rintro ⟨f,eq,hf⟩
  refine ⟨⟨f,(a.1.mem_pairClosure _).mpr fun x y => (a.eq _ _ _ _).mp (eq x y)⟩,?_⟩
  exact ((same_map _).mp hf).trans (Subgroup.range_subtype _)

end ThreePlane.Exchange.Wreath
