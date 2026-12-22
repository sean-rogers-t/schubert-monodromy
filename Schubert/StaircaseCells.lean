module

public import Schubert.StaircaseProfile

@[expose] public section

/-! # Interlacing paths contain exactly the maximal chain-avoiding supports -/

noncomputable section
namespace Schubert.Staircase
open Finset

variable {k m s : ℕ} {a : Fin s → ℕ}

namespace Track

variable (P : Track k m s)

def run (i : Fin s) (j : Fin k) := Icc (P.node i.castSucc j) (P.node i.succ j)

def cells : Cells k m s := fun i => univ.biUnion (P.run i)

theorem mem (i : Fin s) (r : Fin (k+m)) :
    r ∈ P.cells i ↔ ∃ j, P.node i.castSucc j ≤ r ∧ r ≤ P.node i.succ j := by
  simp [cells,run]

theorem monotone (j : Fin k) : Monotone (fun t => P.node t j) :=
  Fin.monotone_iff_le_succ.mpr (fun i => P.step i j)

theorem anti (t : Fin (s+1)) : StrictAnti (P.node t) := by
  intro j l h
  cases t using Fin.cases with
  | zero =>
    rw [Fin.lt_def,P.start,P.start]
    omega
  | succ i => exact (P.gap i j l h).trans_le (P.step i j)

theorem disjoint (i : Fin s) : (↑(univ : Finset (Fin k)) : Set _).PairwiseDisjoint (P.run i) := by
  intro j _ l _ ne
  apply Finset.disjoint_left.mpr
  intro r hr hs
  obtain ⟨u,v⟩ := mem_Icc.mp hr
  obtain ⟨u',v'⟩ := mem_Icc.mp hs
  rcases lt_or_gt_of_ne ne with h|h
  · exact (P.gap i j l h).not_ge (u.trans v')
  · exact (P.gap i l j h).not_ge (u'.trans v)

theorem avoids : ¬ Chain P.cells (k+1) := by
  rintro ⟨x,y,hx,hy,hm⟩
  choose j u v using fun t => (P.mem _ _).mp (hm t)
  have hj : StrictMono j := by
    intro t l lt
    by_contra! h
    have ix : (x t).succ ≤ (x l).castSucc := Fin.le_def.mpr (Fin.lt_def.mp (hx lt))
    exact (hy lt).not_ge ((v t).trans (((P.monotone (j t)) ix).trans
      (((P.anti _).antitone h).trans (u l))))
  have := Fintype.card_le_of_injective _ hj.injective
  simp at this

end Track

theorem subset_profile (C : Cells k m s) (avoid : ¬ Chain C (k+1)) (i : Fin s) :
    C i ⊆ (profile C).cells i := by
  intro r hr
  apply ((profile C).mem i r).mpr
  have hk : 0 < k := by
    by_contra! h
    have e : k = 0 := by omega
    apply avoid
    subst k
    exact (Ends.one hr).chain
  let D := univ.filter fun j : Fin k => r.val ≤ height C (i.val+1) j
  have non : D.Nonempty := ⟨⟨0,hk⟩,mem_filter.mpr
    ⟨mem_univ _,Ends.le (j:=⟨0,hk⟩) (Ends.one hr)⟩⟩
  let j := max' D non
  refine ⟨j,?_,(mem_filter.mp (max'_mem D non)).2⟩
  change height C i.val j ≤ r.val
  by_contra! hi
  have low : k-1-j.val ≤ r.val := by
    by_contra! hh
    let l : Fin k := ⟨j.val+1,by omega⟩
    have le : r.val ≤ k-1-l.val := by change r.val ≤ k-1-(j.val+1); omega
    have hj : l ≤ j := le_max' D l (mem_filter.mpr
      ⟨mem_univ _,le.trans (le_height _ _ _)⟩)
    exact Nat.not_succ_le_self j.val hj
  rcases height_cases C i.val j with e|⟨p,hp,e⟩
  · omega
  have he := hp.append (p:=r) (by omega) hr
  by_cases hl : j.val+1 < k
  · let l : Fin k := ⟨j.val+1,hl⟩
    have hj : l ≤ j := le_max' D l (mem_filter.mpr ⟨mem_univ _,Ends.le (j:=l) he⟩)
    exact Nat.not_succ_le_self j.val hj
  · rw [show j.val+1 = k by omega] at he
    exact avoid he.chain

end Schubert.Staircase
