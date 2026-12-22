module

public import Schubert.Support

@[expose] public section

/-!
# From a matrix relation to the active marks

Column j is the tensor of the mark v (g j) with the frame vector b j.
The column set J can be any finite type, including α × β for a square matrix.
Independence is needed only within a single frame, and general position
is needed only for the final spanning result.
-/

namespace Schubert.Blocks

variable {K α β ι J : Type*} [Field K] [Fintype J] [DecidableEq ι]
  {g : J → ι} {b : J → β → K} {x : J → K}

/-- Combine the column coefficients in each frame into a single vector. -/
def grouped (g : J → ι) (b : J → β → K) (x : J → K) (i : ι) : β → K :=
  ∑ j : {j // g j = i}, x j • b j

/-- Independent frame vectors prevent cancellation of a whole active block. -/
theorem grouped_ne_zero_iff
    (hb : ∀ i, LinearIndependent K (fun j : {j // g j = i} ↦ b j)) (i : ι) :
    grouped g b x i ≠ 0 ↔ ∃ j, g j = i ∧ x j ≠ 0 := by
  constructor
  · intro hi
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    exact ⟨j, j.property, fun h ↦ hj (by rw [h, zero_smul])⟩
  · rintro ⟨j, hg, hx⟩ hu
    exact hx (Fintype.linearIndependent_iff.mp (hb i) (fun a ↦ x a) hu ⟨j, hg⟩)

theorem grouped_ne_zero
    (hb : ∀ i, LinearIndependent K (fun j : {j // g j = i} ↦ b j)) (hx : x ≠ 0) :
    grouped g b x ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  exact Function.ne_iff.mpr ⟨g j, (grouped_ne_zero_iff hb _).mpr ⟨j, rfl, hj⟩⟩

/-- The active marks can be read directly from the support of the column vector. -/
theorem active_marks_eq {V : Type*} (v : ι → V)
    (hb : ∀ i, LinearIndependent K (fun j : {j // g j = i} ↦ b j)) :
    {w | ∃ i, grouped g b x i ≠ 0 ∧ v i = w} =
      {w | ∃ j, x j ≠ 0 ∧ v (g j) = w} := by
  ext w
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨j, hg, hj⟩ := (grouped_ne_zero_iff hb i).mp hi
    exact ⟨j, hj, congrArg v hg⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨g j, (grouped_ne_zero_iff hb _).mpr ⟨j, rfl, hj⟩, rfl⟩

variable [Fintype ι] {v : ι → α → K}

/-- Regroup each row equation by mark. -/
theorem grouped_relation
    (relation : ∀ a r, ∑ j, (v (g j) a * b j r) * x j = 0) :
    ∀ r, ∑ i, grouped g b x i r • v i = 0 := by
  intro r
  funext a
  simp only [grouped, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Finset.sum_mul]
  rw [← relation a r, ← Fintype.sum_fiberwise g (fun j ↦ (v (g j) a * b j r) * x j)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [j.property]
  ac_rfl

/-- For marks in linear general position, a nonzero column relation uses marks
spanning the whole space. -/
theorem span_eq_top [Fintype α]
    (gp : ∀ s : Finset ι, s.card ≤ Fintype.card α → LinearIndependent K (fun i : s ↦ v i))
    (hb : ∀ i, LinearIndependent K (fun j : {j // g j = i} ↦ b j))
    (hx : x ≠ 0) (relation : ∀ a r, ∑ j, (v (g j) a * b j r) * x j = 0) :
    Submodule.span K {w | ∃ j, x j ≠ 0 ∧ v (g j) = w} = ⊤ := by
  rw [← active_marks_eq v hb]
  exact Support.span_eq_top (by simpa only [Module.finrank_pi] using gp)
    (grouped_relation relation) (grouped_ne_zero hb hx)

end Schubert.Blocks
