module

public import ThreeGlobal.RealizeTower
public import ThreeGlobal.ExchangeExample
public import ThreeGlobal.RealizeShape

/-!
# Realizations over a specified constant field

Occurrence compares geometric permutation images, so both kernels
and abstract coordinate names are immaterial. The base cases follow
from the four equal rectangles.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open Equiv Wreath Letters ThreePlane.Frame Finset

variable {K Q P I Y : Type} [Field K] [Group Q] [Group P]
  {q : Q →* Perm I} {α : P →* Perm Y} {j : ℕ}

def relabel (e : I ≃ Y) (j : ℕ) : Subsets I j ≃ Subsets Y j where
  toFun s := ⟨s.val.map e.toEmbedding,(card_map _).trans s.prop⟩
  invFun s := ⟨s.val.map e.symm.toEmbedding,(card_map _).trans s.prop⟩
  left_inv s := by
    apply Subtype.ext
    exact Finset.ext fun x => by simp only [mem_map_equiv,symm_symm,Equiv.symm_apply_apply]
  right_inv s := by
    apply Subtype.ext
    exact Finset.ext fun x => by simp only [mem_map_equiv,symm_symm,Equiv.apply_symm_apply]

theorem relabel_same (e : I ≃ Y) (j : ℕ) :
    SameAction (subsetAction I j) (subsetAction Y j) (relabel e j) := by
  constructor
  · intro p
    refine ⟨e.symm.trans (p.trans e),fun s => Subtype.ext (Finset.ext fun y => ?_)⟩
    change y ∈ (subsetPerm _ p s).val.map e.toEmbedding ↔
      y ∈ (subsetPerm _ _ _).val
    rw [mem_map_equiv,mem_subsetPerm,mem_subsetPerm]
    change _ ↔ _ ∈ s.val.map e.toEmbedding
    simp only [mem_map_equiv,symm_trans_apply,symm_symm,Equiv.symm_apply_apply]
  intro r
  refine ⟨e.trans (r.trans e.symm),fun s => Subtype.ext (Finset.ext fun y => ?_)⟩
  change y ∈ (subsetPerm _ _ _).val.map e.toEmbedding ↔
    y ∈ (subsetPerm _ r _).val
  rw [mem_map_equiv,mem_subsetPerm,mem_subsetPerm]
  change _ ↔ _ ∈ s.val.map e.toEmbedding
  simp only [mem_map_equiv,symm_trans_apply,symm_symm,Equiv.apply_symm_apply]

def Occurs (K : Type) [Field K] (q : Q →* Perm I) : Prop :=
  ∃ ι : Type, ∃ (_ : Fintype ι) (n m k : ℕ) (a : ι → Fin k → ℕ), Shape a n m ∧
    ∃ e, SameAction (geometricAction K n m a) q e

theorem Occurs.transfer {e : I ≃ Y} (occ : Occurs K q) (h : SameAction q α e) :
    Occurs K α := by
  obtain ⟨ι,t,n,m,k,a,s,f,hf⟩ := occ
  exact ⟨ι,t,n,m,k,a,s,_,hf.trans h⟩

theorem occurs_subset (K : Type) [Field K] [CharZero K] [Fintype I]
    (le : j ≤ Fintype.card I) : Occurs K (subsetAction I j) := by
  obtain ⟨s,e,h⟩ := Four.realize K le
  exact ⟨Fin 4,inferInstance,_,_,_,_,s,_,h.trans (relabel_same (Fintype.equivFin I).symm j)⟩

theorem occurs_point (K : Type) [Field K] [CharZero K] (one : ∃ i : I, ∀ x, x = i) :
    Occurs K q := by
  obtain ⟨i,hi⟩ := one
  have ss (s t : Subsets Unit 0) : s = t := by
    exact Subtype.ext ((card_eq_zero.mp s.prop).trans (card_eq_zero.mp t.prop).symm)
  let e : Subsets Unit 0 ≃ I := ⟨fun _ => i,fun _ => ⟨∅,rfl⟩,
    fun _ => ss _ _,fun x => (hi x).symm⟩
  exact (occurs_subset (I := Unit) K (Nat.zero_le _)).transfer
    (e := e) ⟨fun _ => ⟨1,fun _ => (hi _).symm⟩,fun _ => ⟨1,fun _ => (hi _).symm⟩⟩

end ThreePlane.Exchange.Realize
