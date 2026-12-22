module

public import Schubert.BFormDivisor
public import Schubert.BFormChange

@[expose] public section

/-!
# The canonical degree, independent of the choice of graph charts

The order condition on a differential includes poles and rules out a
locally zero germ anywhere. Every such differential has the same degree.
The first clause prevents vacuity, both for atlases and for forms.
-/

noncomputable section
namespace Schubert.BForm
open Filter Topology Module BGen BVal PenFlag OneInput BCut

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ} {i : ι}
    {P : Flag ℂ α β a i} {d : ℕ}

def HasCanonical (P : Flag ℂ α β a i) (δ : ℤ) : Prop :=
  Nonempty (Frames P) ∧ ∀ A : Frames P,
    (∃ c n, HasOrder (fun y => (A y).e) c n) ∧
    ∀ c n, HasOrder (fun y => (A y).e) c n →
      Function.HasFiniteSupport n ∧ (∑ᶠ y, n y) = δ

omit [Fintype ι] in
theorem HasCanonical.unique {δ ε : ℤ} (h : HasCanonical P δ) (h' : HasCanonical P ε) :
    δ = ε := by
  obtain ⟨A⟩ := h.1
  obtain ⟨c,n,hc⟩ := (h.2 A).1
  exact ((h.2 A).2 c n hc).2.symm.trans ((h'.2 A).2 c n hc).2

omit [Fintype ι] in
theorem of_one [CompactSpace (Total P)] (A : Frames P)
    {c : Total P → ℂ} {n : Total P → ℤ} {δ : ℤ}
    (hc : HasOrder (fun y => (A y).e) c n)
    (fn : Function.HasFiniteSupport n) (sum : (∑ᶠ y, n y) = δ) :
    HasCanonical P δ := by
  refine ⟨⟨A⟩,fun B => ?_⟩
  obtain ⟨c',h'⟩ := change A B hc
  refine ⟨⟨c',n,h'⟩,?_⟩
  intro u m hm
  obtain ⟨fin,eq⟩ := degree_eq (fun y => ⟨(B y).mem,(B y).zero⟩) h' hm fn
  exact ⟨fin,eq.trans sum⟩

/-- Riemann–Hurwitz for the degree of actual meromorphic one-forms.
No topological Euler argument enters this proof. -/
theorem canonical_ramification (H : PencilTheorem P d)
    (pos : ∀ j, 0 < a j) (cap : ∀ j, a j ≤ Fintype.card β)
    (total : ∑ j, a j = Fintype.card α * Fintype.card β) (hm : 0 < Fintype.card β)
    (C : Cuts P) (sm : Smooth P) :
    HasCanonical P (((branchValues P).ncard : ℤ) -
      2 * Presentation.number (Fintype.card α) (Fintype.card β) a) := by
  let := H.compact
  have clean : Clean P := ⟨C.avoids,C.lines⟩
  obtain ⟨S⟩ := sections pos cap hm C
  obtain ⟨ψ⟩ := wedge P
  let D (z : Total P) := Classical.choice (disk_index H cap total z)
  choose A ha using fun z => imm_patch pos cap total clean sm z (D z)
  obtain ⟨fin,eq⟩ := divisor_degree H pos cap (S.sl i)
  exact of_one A (differential A ψ (S.sl i) pos cap total clean sm D ha) fin eq

/-- Adjunction expressed entirely in terms of rectangle coefficients. -/
theorem canonical_formula (H : PencilTheorem P d)
    (pos : ∀ j, 0 < a j) (cap : ∀ j, a j ≤ Fintype.card β)
    (total : ∑ j, a j = Fintype.card α * Fintype.card β) (hm : 0 < Fintype.card β)
    (C : Cuts P) (sm : Smooth P) :
    HasCanonical P (canonical (Fintype.card α) (Fintype.card β) (reduced a i)) := by
  have h := canonical_ramification H pos cap total hm C sm
  rwa [branch_count P H pos cap total hm C sm,add_sub_cancel_right] at h

end Schubert.BForm
