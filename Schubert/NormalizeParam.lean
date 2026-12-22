module

public import Schubert.PivotRows
public import Schubert.Slice

@[expose] public section

/-!
# Normalizing a family of mark and equation coordinates

The normalizing denominators are the selected coordinates of the marks
and the pivot determinants of the equations. At an already normalized
specialization all these denominators are one, so every fraction can be
evaluated there using its original numerator and denominator.
-/

noncomputable section
namespace Schubert.Param

open Framed

variable {R F K α β ι δ : Type*} [Fintype β] {a : ι → ℕ}

/-- Selected coordinate of the i-th mark. -/
def markD (x : Labels α β ι δ a → R) (p : ι → α) (i : ι) : R :=
  x (.inl (.inl (p i, i)))

/-- Read the i-th equation matrix from the full list of chart entries. -/
def rowM (x : Labels α β ι δ a → R) (i : ι) :
    Matrix (Fin (Fintype.card β - a i)) β R :=
  Matrix.of fun h r ↦ x (.inl (.inr (⟨i, h⟩, r)))

variable [CommRing R] [Field F]

/-- Use a unit mark coordinate and identity pivot columns, leaving all
other chart parameters unchanged. -/
def normalize (φ : R →+* F) (x : Labels α β ι δ a → R)
    (p : ι → α) (q : ∀ i, Fin (Fintype.card β - a i) → β) :
    Labels α β ι δ a → F
  | .inl (.inl (r, i)) => φ (x (.inl (.inl (r, i)))) / φ (markD x p i)
  | .inl (.inr (⟨i, h⟩, r)) =>
    φ (cleared (q i) (rowM x i) h r) / φ (den (q i) (rowM x i))
  | .inr l => φ (x (.inr l))

/-- The fractions defining a normalized chart point specialize simultaneously,
without requiring a field map from F to K. -/
theorem specializes [Field K] [DecidableEq β]
    (φ : R →+* F) (hinj : Function.Injective φ) (E : R →+* K)
    (x : Labels α β ι δ a → R)
    {v : ι → α → K} {N : Equations K ι β a} {p : ι → α}
    {q : ∀ i, Fin (Fintype.card β - a i) → β}
    (norm : Slice.Normalized v N p q) (extra : δ → K)
    (hs : ∀ j, E (x j) = coordinates v N extra j) :
    (∀ i, φ (markD x p i) ≠ 0) ∧
    (∀ i, φ (den (q i) (rowM x i)) ≠ 0) ∧
    ∀ j, ∃ n d : R, E d ≠ 0 ∧ normalize φ x p q j * φ d = φ n ∧
      coordinates v N extra j * E d = E n := by
  have mark (i : ι) : E (markD x p i) = 1 :=
    (hs (.inl (.inl (p i, i)))).trans (norm.marks i)
  have piv (i : ι) (h j : Fin (Fintype.card β - a i)) :
      E (rowM x i h (q i j)) = if h = j then 1 else 0 :=
    (hs (.inl (.inr (⟨i, h⟩, q i j)))).trans (norm.rows i j h)
  have det (i : ι) : E (den (q i) (rowM x i)) = 1 :=
    den_eval E (q i) (rowM x i) (piv i)
  have nz {d : R} (hd : E d = 1) : φ d ≠ 0 := by
    intro h
    have hz : d = 0 := hinj (h.trans (map_zero φ).symm)
    exact zero_ne_one ((map_zero E).symm.trans (hz ▸ hd))
  refine ⟨fun i ↦ nz (mark i), fun i ↦ nz (det i), ?_⟩
  rintro ((⟨r, i⟩ | ⟨⟨i, h⟩, r⟩) | l)
  · refine ⟨x (.inl (.inl (r, i))), markD x p i, by rw [mark]; exact one_ne_zero,
      div_mul_cancel₀ _ (nz (mark i)), ?_⟩
    rw [mark, mul_one, hs]
  · refine ⟨cleared (q i) (rowM x i) h r, den (q i) (rowM x i),
      by rw [det]; exact one_ne_zero, div_mul_cancel₀ _ (nz (det i)), ?_⟩
    rw [det, mul_one, cleared_eval E (q i) (rowM x i) (piv i)]
    exact (hs (.inl (.inr (⟨i, h⟩, r)))).symm
  · refine ⟨x (.inr l), 1, by simp, ?_, ?_⟩
    · rw [map_one, mul_one]
      rfl
    · rw [map_one, mul_one, hs]

end Schubert.Param
