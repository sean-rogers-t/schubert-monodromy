module

public import ThreeGlobal.ExchangeBitsLocal
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Normalizing the image inside the group preserving all pair orbits

We count conjugates under permutations that preserve every pair label.
The ambient symmetric group is only used to hold the subgroups.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Wreath

open Equiv Letters
open scoped Classical

variable {G Q Ω I Λ : Type} [Group G] [Group Q]
  {π : G →* Perm Ω} {q : Q →* Perm I}
  {z : Ω → Ω → ℕ} {w : I → I → ℕ} {xs : List (ℕ × ℕ)}
  {C : Type} {j : ℕ} {e : Ω ≃ I × Subsets Λ j}

/-- The normalizer of the image, restricted to pair-preserving permutations. -/
def pairNormalizer (π : G →* Perm Ω) : Subgroup (Perm Ω) :=
  pairClosure π ⊓ Subgroup.normalizer π.range

theorem range_le_pairNormalizer (π : G →* Perm Ω) : π.range ≤ pairNormalizer π :=
  le_inf (range_le_pairClosure π) Subgroup.le_normalizer

theorem pairNormalizer_le (π : G →* Perm Ω) : pairNormalizer π ≤ pairClosure π :=
  inf_le_left

/-- Conjugation only by elements preserving each pair orbit. -/
def pairConjugates (π : G →* Perm Ω) : Set (Subgroup (Perm Ω)) :=
  Set.range fun u : pairClosure π => π.range.map (MulAut.conj u.val).toMonoidHom

open scoped Pointwise in
theorem pairConjugates_ncard (π : G →* Perm Ω) :
    (pairConjugates π).ncard = (pairNormalizer π).relIndex (pairClosure π) := by
  let := MulAction.compHom (Subgroup (Perm Ω)) (MulAut.conj.comp (pairClosure π).subtype)
  have stabilizer : MulAction.stabilizer (pairClosure π) π.range =
      (pairNormalizer π).subgroupOf (pairClosure π) := by
    ext u
    rw [MulAction.mem_stabilizer_iff]
    change π.range.map (MulAut.conj u.val).toMonoidHom = π.range ↔
      u.val ∈ pairClosure π ∧ u.val ∈ Subgroup.normalizer π.range
    rw [and_iff_right u.prop,Subgroup.mem_normalizer_iff_map_conj_eq]
    rfl
  have eq := MulAction.index_stabilizer (pairClosure π) π.range
  rw [stabilizer] at eq
  exact eq.symm

theorem normalizer_iff_move [Finite Ω] (π : G →* Perm Ω) (p : Perm Ω) :
    p ∈ Subgroup.normalizer π.range ↔ ∀ g, ∃ h, ∀ x, π h (p x) = p (π g x) := by
  constructor
  · intro mem g
    obtain ⟨h,eq⟩ := (Subgroup.mem_normalizer_iff.mp mem (π g)).mp ⟨g,rfl⟩
    exact ⟨h,fun x => by rw [eq]; simp⟩
  intro lift
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  refine Subgroup.eq_of_le_of_card_ge ?_
    (Subgroup.card_map_of_injective (MulAut.conj p).injective).ge
  rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
  obtain ⟨h,move⟩ := lift g
  refine ⟨h,Perm.ext fun y => ?_⟩
  obtain ⟨x,rfl⟩ := p.surjective y
  change π h (p x) = (p * π g * p⁻¹) (p x)
  simp [move]

/-- A pair isometry normalizing the genuine image. -/
abbrev NormalIsometries (π : G →* Perm Ω) (z : Ω → Ω → ℕ) :=
  {p : Isometries z // p.val ∈ Subgroup.normalizer π.range}

theorem Numbering.normalizer_card (a : Numbering π xs z) :
    Nat.card (pairNormalizer π) = Nat.card (NormalIsometries π z) := by
  let d := Equiv.subtypeSubtypeEquivSubtypeInter
    (fun p : Perm Ω => ∀ x y, z (p x) (p y) = z x y)
    (fun p : Perm Ω => p ∈ Subgroup.normalizer π.range)
  refine Nat.card_congr ((Equiv.subtypeEquivRight ?_).trans d.symm)
  intro p
  exact and_congr (a.mem_pairClosure p) Iff.rfl

end ThreePlane.Exchange.Wreath
