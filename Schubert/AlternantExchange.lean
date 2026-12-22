module

public import Schubert.AlternantIncrement

@[expose] public section

/-! # Sign-reversing straightening for complete homogeneous multiplication

An increment fails the horizontal-strip condition at a row when that row grows
past the *original* length of the preceding row.  Exchange the shifted lengths
at the last failure.  This leaves every subsequent test unchanged.  The last
failure persists, so the same exchange restores the original increment.
-/

noncomputable section
namespace Schubert.Alternant
open MvPolynomial Finset

variable {k t : ℕ} {x d : Fin k → ℕ}

theorem weight_add (x d : Fin k → ℕ) : weight (x+d) = weight x + d := by
  funext j
  simp only [weight, Pi.add_apply]
  omega

theorem weight_injective : Function.Injective (@weight k) := by
  intro x y h
  funext j
  exact Nat.add_right_cancel (congrFun h j)

theorem weight_strict (hx : Antitone x) : StrictAnti (weight x) := by
  intro i j hij
  have := hx hij.le
  simp only [weight]
  omega

/-- After the increment, no lower row surpasses the original width of
any row above it. This is horizontal-strip interlacing. -/
def Fits (x d : Fin k → ℕ) : Prop := ∀ j l, j < l → x l + d l ≤ x j

instance fitsDec (x d : Fin k → ℕ) : Decidable (Fits x d) := by
  unfold Fits
  infer_instance

theorem Fits.anti (h : Fits x d) : Antitone (x+d) := by
  intro j l hjl
  rcases hjl.eq_or_lt with rfl | hjl
  · exact le_rfl
  · exact (h j l hjl).trans (Nat.le_add_right _ _)

namespace Exchange

def prev (l : Fin k) : Fin k := ⟨l.val - 1, by omega⟩

theorem prev_lt {l : Fin k} (h : 0 < l.val) : prev l < l := by
  change l.val - 1 < l.val
  omega

def faults (x d : Fin k → ℕ) : Finset (Fin k) :=
  univ.filter fun l => 0 < l.val ∧ x (prev l) < x l + d l

theorem mem_faults {l : Fin k} :
    l ∈ faults x d ↔ 0 < l.val ∧ x (prev l) < x l + d l := by
  simp [faults]

theorem faults_nonempty (hx : Antitone x) :
    ¬ Fits x d ↔ (faults x d).Nonempty := by
  constructor
  · intro h
    simp only [Fits, not_forall, not_le] at h
    obtain ⟨j,l,hjl,h⟩ := h
    have hprev : j ≤ prev l := by
      change j.val ≤ l.val - 1
      omega
    exact ⟨l, mem_faults.mpr ⟨by omega, (hx hprev).trans_lt h⟩⟩
  · rintro ⟨l,hl⟩ hf
    obtain ⟨hpos,hbad⟩ := mem_faults.mp hl
    exact hbad.not_ge (hf _ _ (prev_lt hpos))

def swapped (x d : Fin k → ℕ) (l : Fin k) : Fin k → ℕ :=
  (weight (x+d) ∘ Equiv.swap (prev l) l) - weight x

/-- The failure ensures both exchanged powers remain above their bases.
Hence no truncation occurs when recovering increments by subtraction. -/
theorem swapped_weight (hx : Antitone x) {l : Fin k} (hl : l ∈ faults x d) :
    weight (x + swapped x d l) = weight (x+d) ∘ Equiv.swap (prev l) l := by
  rw [weight_add]
  funext j
  simp only [swapped, Pi.add_apply, Pi.sub_apply, Function.comp_apply]
  apply Nat.add_sub_of_le
  obtain ⟨hpos,hbad⟩ := mem_faults.mp hl
  by_cases h : j = prev l
  · subst j
    rw [Equiv.swap_apply_left]
    simp only [weight, Pi.add_apply]
    have hp : (prev l).val = l.val - 1 := rfl
    omega
  by_cases h' : j = l
  · subst j
    rw [Equiv.swap_apply_right, weight_add, Pi.add_apply]
    exact (weight_strict hx (prev_lt hpos)).le.trans (Nat.le_add_right _ _)
  rw [Equiv.swap_apply_of_ne_of_ne h h', weight_add, Pi.add_apply]
  exact Nat.le_add_right _ _

theorem swapped_sum (hx : Antitone x) {l : Fin k} (hl : l ∈ faults x d) :
    ∑ j, swapped x d l j = ∑ j, d j := by
  have h := congrArg (fun f : Fin k → ℕ => ∑ j, f j) (swapped_weight hx hl)
  simp only [Function.comp_apply, Equiv.sum_comp, weight_add, Pi.add_apply,
    Finset.sum_add_distrib] at h
  exact Nat.add_left_cancel h

theorem swapped_fault (hx : Antitone x) {l : Fin k} (hl : l ∈ faults x d) :
    l ∈ faults x (swapped x d l) := by
  have hpos := (mem_faults.mp hl).1
  refine mem_faults.mpr ⟨hpos, ?_⟩
  have he := congrFun (swapped_weight hx hl) l
  simp only [Function.comp_apply, Equiv.swap_apply_right, weight, Pi.add_apply] at he
  have hp : (prev l).val = l.val - 1 := rfl
  omega

theorem swapped_after (hx : Antitone x) {l q : Fin k} (hl : l ∈ faults x d)
    (hq : l < q) : swapped x d l q = d q := by
  have he := congrFun (swapped_weight hx hl) q
  have hp := prev_lt (mem_faults.mp hl).1
  rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (hp.trans hq).ne' hq.ne',
    weight_add, weight_add, Pi.add_apply, Pi.add_apply] at he
  exact Nat.add_left_cancel he

end Exchange
end Schubert.Alternant
