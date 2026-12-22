module

public import Schubert.StaircaseRows

@[expose] public section

/-! # Decreasing chains in supports of matrices -/

noncomputable section
namespace Schubert.Staircase
open Finset

variable {k m s : ℕ} {a : Fin s → ℕ}

/-- In matrix notation each column is indexed by a condition. -/
abbrev Cells (k m s : ℕ) := Fin s → Finset (Fin (k+m))

/-- An antidiagonal on the selected matrix positions. -/
def Chain (C : Cells k m s) (l : ℕ) : Prop :=
  ∃ x : Fin l → Fin s, ∃ y : Fin l → Fin (k+m), StrictMono x ∧ StrictAnti y ∧
    ∀ j, y j ∈ C (x j)

/-- The lower bounds come from requiring incidence with independent
linear spaces. The forbidden chain is the vanishing of each initial
antidiagonal of a minor of order k+1. -/
def Valid (a : Fin s → ℕ) (C : Cells k m s) : Prop :=
  (∀ i, k + a i ≤ (C i).card) ∧ ¬ Chain C (k+1)

/-- A chain with j+1 terms ending in row r, strictly before cut t. -/
def Ends (C : Cells k m s) (j t : ℕ) (r : Fin (k+m)) : Prop :=
  ∃ x : Fin (j+1) → Fin s, ∃ y : Fin (j+1) → Fin (k+m), StrictMono x ∧ StrictAnti y ∧
    (∀ l, y l ∈ C (x l)) ∧ (x (Fin.last j)).val < t ∧ y (Fin.last j) = r

variable {C : Cells k m s} {j t u : ℕ} {r : Fin (k+m)} {i : Fin s}

theorem Ends.chain (h : Ends C j t r) : Chain C (j+1) := by
  obtain ⟨x,y,hx,hy,mem,_⟩ := h
  exact ⟨x,y,hx,hy,mem⟩

theorem Ends.mono (h : Ends C j t r) (lt : t ≤ u) : Ends C j u r := by
  obtain ⟨x,y,hx,hy,mem,e,p⟩ := h
  exact ⟨x,y,hx,hy,mem,e.trans_le lt,p⟩

theorem Ends.one (mem : r ∈ C i) : Ends C 0 (i.val+1) r :=
  ⟨fun _ => i,fun _ => r,fun _ _ h => (by omega),fun _ _ h => (by omega),
    fun _ => mem,Nat.lt_succ_self _,rfl⟩

private theorem snoc_mono {n : ℕ} {X : Type*} [Preorder X]
    {x : Fin (n+1) → X} (h : StrictMono x) {v : X} (hv : x (Fin.last n) < v) :
    StrictMono (Fin.snoc (α:=fun _ => X) x v) := by
  intro b c hbc
  induction b using Fin.lastCases with
  | last => exact False.elim ((Fin.le_last c).not_gt hbc)
  | cast b =>
    induction c using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last,Fin.snoc_castSucc]
      exact (h.monotone (Fin.le_last b)).trans_lt hv
    | cast c =>
      rw [Fin.snoc_castSucc,Fin.snoc_castSucc]
      exact h (Fin.strictMono_castSucc.lt_iff_lt.mp hbc)

theorem Ends.append {p : Fin (k+m)} (h : Ends C j i.val r) (lt : p < r)
    (mem : p ∈ C i) : Ends C (j+1) (i.val+1) p := by
  obtain ⟨x,y,hx,hy,hyc,he,rfl⟩ := h
  refine ⟨Fin.snoc (α:=fun _ => Fin s) x i,Fin.snoc (α:=fun _ => Fin (k+m)) y p,
    snoc_mono hx he,snoc_mono (X:=(Fin (k+m))ᵒᵈ) hy lt,?_,?_,?_⟩
  · intro l
    induction l using Fin.lastCases with
    | last => simpa only [Fin.snoc_last]
    | cast l => simpa only [Fin.snoc_castSucc] using hyc l
  · rw [Fin.snoc_last]; exact Nat.lt_succ_self _
  · rw [Fin.snoc_last]

theorem Ends.drop (h : Ends C (j+1) (t+1) r) :
    ∃ p, r < p ∧ Ends C j t p := by
  obtain ⟨x,y,hx,hy,mem,lt,rfl⟩ := h
  have e := hx (Fin.castSucc_lt_last (Fin.last j))
  exact ⟨y (Fin.last j).castSucc,hy (Fin.castSucc_lt_last _),
    x ∘ Fin.castSucc,y ∘ Fin.castSucc,hx.comp Fin.strictMono_castSucc,
    hy.comp_strictMono Fin.strictMono_castSucc,fun l => mem _,by
      simp only [Function.comp_apply]; omega,rfl⟩

theorem Ends.bound (h : Ends C j t r) : r.val + j < k + m := by
  induction j generalizing t r with
  | zero => exact r.isLt
  | succ j ih =>
    obtain ⟨p,lt,hp⟩ := (h.mono (Nat.le_succ t)).drop
    have := ih hp
    omega

end Schubert.Staircase
