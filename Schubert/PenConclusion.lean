module

public import Schubert.PenSlice
public import Schubert.PenScheme
public import Schubert.PenInertia

@[expose] public section

/-! # Scheme-open parameters and variation of one input

The flag open is induced by a Zariski open in the product of
Grassmannian schemes. We give the numerical versions of both results.
-/

noncomputable section
namespace Schubert.OneInput
open PenFlag PenZariski

theorem General.scheme_open {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]
    {a : ι → ℕ} {i : ι} {U : Set (Flag ℂ α β a i)} (h : General U) :
    ∃ V : (PenScheme.Ambient ℂ α β a i).Opens, U = PenScheme.point ⁻¹' (V : Set _) :=
  PenScheme.scheme_open ((openFlags_iff _).mpr h.2.1)

end Schubert.OneInput

namespace Schubert.Special
open OneInput PenFlag Presentation

variable (k m s : ℕ) (a : Fin s → ℕ) (hk : 0 < k) (hm : 0 < m)
    (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ m) (total : ∑ i, a i = k*m)
include hk hm pos cap total

/-- A Zariski open of the ambient product of Grassmannians, meeting the
flag locus, with the full theorem at every flag it contains. -/
theorem pencil_scheme :
    letI : NeZero k := ⟨hk.ne'⟩
    let d := (integrate k m (∏ i, sigma k m (a i))).toNat
    ∀ i : Fin s, ∃ V : (PenScheme.Ambient ℂ (Fin k) (Fin m) a i).Opens,
      (∃ P : Flag ℂ (Fin k) (Fin m) a i, PenScheme.point P ∈ V) ∧
      ∀ P : Flag ℂ (Fin k) (Fin m) a i, PenScheme.point P ∈ V → PencilTheorem P d := by
  let : NeZero k := ⟨hk.ne'⟩
  intro d i
  obtain ⟨U,h,ok⟩ := (pencil k m s a hk hm pos cap total).2.2 i
  obtain ⟨V,rfl⟩ := h.scheme_open
  exact ⟨V,h.1,ok⟩

/-- With the remaining planes general and fixed, moving one input
through the full transverse part of its Grassmannian realizes all
permutations of the solutions. -/
theorem one_plane :
    letI : NeZero k := ⟨hk.ne'⟩
    let d := (integrate k m (∏ i, sigma k m (a i))).toNat
    ∀ i : Fin s, ∃ U : Set (Fixed (Fin k) (Fin m) a i),
      U.Nonempty ∧ FixedOpen U ∧
      (∀ V, FixedOpen V → V.Nonempty → (U ∩ V).Nonempty) ∧
      ∀ F ∈ U, SliceFull F d := by
  let : NeZero k := ⟨hk.ne'⟩
  have hk' : 0 < Fintype.card (Fin k) := by simpa
  have hm' : 0 < Fintype.card (Fin m) := by simpa
  have cap' : ∀ i, a i ≤ Fintype.card (Fin m) := by simpa
  have total' : ∑ i, a i = Fintype.card (Fin k) * Fintype.card (Fin m) := by simpa
  intro d i
  have h := OneInput.one_plane hk' hm' pos cap' total' i
  rw [count hk' hm' cap' total' ℂ,Fintype.card_fin,Fintype.card_fin] at h
  unfold d
  rw [degree_formula,Int.toNat_natCast]
  exact h

end Schubert.Special
