module

public import Schubert.BKPFormula

@[expose] public section

/-! # Comparing two possible moving conditions

The same permutation puts the chosen pair first for both relaxations.
Every other part, including each zero part, stays in a common tail.
-/

noncomputable section
namespace Schubert.KP

variable {s : ℕ}

def two (p q : ℕ) (c : Fin s → ℕ) : Fin (s+2) → ℕ :=
  Fin.cons (α:=fun _ => ℕ) p (Fin.cons (α:=fun _ => ℕ) q c)

theorem reorder (k m : ℕ) [NeZero k] (a : Fin s → ℕ) {i j : Fin s} (hne : i ≠ j) :
    ∃ (n : ℕ) (c : Fin n → ℕ),
      BGen.g k m (BCut.reduced a i) = BGen.g k m (two (a i-1) (a j) c) ∧
      BGen.g k m (BCut.reduced a j) = BGen.g k m (two (a i) (a j-1) c) := by
  match s with
  | 0 => exact i.elim0
  | 1 => exact (hne (Subsingleton.elim _ _)).elim
  | n+2 =>
    obtain ⟨e,hi,hj⟩ := PenMotion.pair_perm
      (show (0 : Fin (n+2)) ≠ (0 : Fin (n+1)).succ by simp) hne
    let tail (b : Fin (n+2) → ℕ) (l : Fin n) := b (e l.succ.succ)
    have permute (b : Fin (n+2) → ℕ) :
        BGen.g k m b = BGen.g k m (two (b i) (b j) (tail b)) := by
      symm
      refine BGen.g_padding e e.injective ?_ (fun l hl => (hl (e.surjective l)).elim) k m
      intro l
      cases l using Fin.cases with
      | zero => simp [two,hi]
      | succ l =>
        cases l using Fin.cases with
        | zero => simp only [two,hj,Fin.cons_succ,Fin.cons_zero]
        | succ l => simp [two,tail]
    have ti : tail (BCut.reduced a i) = tail a := by
      funext l
      have ne : e l.succ.succ ≠ i := hi ▸ e.injective.ne (by simp)
      simp [tail,BCut.reduced,ne]
    have tj : tail (BCut.reduced a j) = tail a := by
      funext l
      have ne : e l.succ.succ ≠ j := hj ▸ e.injective.ne
        (fun h => Fin.succ_ne_zero l (Fin.succ_inj.mp h))
      simp [tail,BCut.reduced,ne]
    refine ⟨n,tail a,?_,?_⟩
    · rw [permute (BCut.reduced a i),ti]
      simp [BCut.reduced,hne.symm]
    rw [permute (BCut.reduced a j),tj]
    simp [BCut.reduced,hne]

end Schubert.KP
