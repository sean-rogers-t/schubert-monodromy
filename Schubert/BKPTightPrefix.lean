module

public import Schubert.BKPLoad

/-!
# Rigid prefixes of trails

Interlacing forces a full row whenever fewer strips remain than there
are rows weakly below it. In particular, if the first s+1−k strips have
at most the capacity of the first row, they fill exactly that row.
-/

@[expose] public section

noncomputable section
namespace Schubert.KP.TightProof
open Finset Alternant

variable {k m s : ℕ} {u : Fin k → ℕ} {b : Fin s → ℕ}

private theorem next_load (a : Fin s → ℕ) (i : Fin s) :
    load a (i.val+1) = load a i.val + a i := by
  have e : a i = ∑ j, if j = i then a j else 0 := by simp
  rw [load,load,e,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [Fin.ext_iff]
  split_ifs <;> omega

theorem area (T : Trail u (fun _ => m) b) (t : Fin (s+1)) :
    ∑ i, T.width t i = (∑ i, u i) + load b t.val := by
  induction t using Fin.induction with
  | zero => simp [T.start,load]
  | succ i ih =>
    rw [T.size i,ih,Fin.val_succ,Fin.val_castSucc,next_load,add_assoc]

theorem full (T : Trail u (fun _ => m) b) (t : Fin (s+1)) (i : Fin k)
    (h : i.val + s < k + t.val) : T.width t i = m := by
  have aux (n : ℕ) (v : Fin (s+1)) (l : Fin k)
      (ht : v.val+n = s) (hl : l.val+n < k) : m ≤ T.width v l := by
    induction n generalizing v l with
    | zero =>
      have e : v = Fin.last s := Fin.ext (by simpa using ht)
      rw [e,T.finish]
    | succ n ih =>
      let r : Fin s := ⟨v.val,by omega⟩
      let j : Fin k := ⟨l.val+1,by omega⟩
      have lt : l < j := Nat.lt_succ_self _
      exact (ih r.succ j (by simp only [r,Fin.val_succ]; omega)
        (by simp only [j]; omega)).trans (T.interlace r l j lt)
  exact le_antisymm (T.bound t i) (aux (s-t.val) t i (by omega) (by omega))

theorem frozen (T : Trail u (fun _ => m) b) (z : Fin k) (hz : z.val = 0)
    (small : u z + load b (s+1-k) ≤ m) :
    u z + load b (s+1-k) = m ∧
      ∀ t : Fin (s+1), t.val ≤ s+1-k → ∀ i, i ≠ z → T.width t i = u i := by
  let r : Fin (s+1) := ⟨s+1-k,by omega⟩
  have hr : r.val = s+1-k := rfl
  have top : T.width r z = m := full T r z (by omega)
  have mono : Monotone T.width := Fin.monotone_iff_le_succ.mpr T.step
  have le (v : Fin (s+1)) (i : Fin k) : u i ≤ T.width v i :=
    (congrFun T.start i).symm.le.trans (mono (Fin.zero_le v) i)
  let rest := univ.erase z
  have bound : ∑ i ∈ rest, u i ≤ ∑ i ∈ rest, T.width r i :=
    sum_le_sum (fun i _ => le r i)
  have eq := area T r
  rw [← add_sum_erase _ _ (mem_univ z),← add_sum_erase _ u (mem_univ z),top,hr] at eq
  change m + (∑ i ∈ rest, T.width r i) = u z + (∑ i ∈ rest, u i) + load b (s+1-k) at eq
  have same : ∑ i ∈ rest, u i = ∑ i ∈ rest, T.width r i := by omega
  refine ⟨by omega,?_⟩
  intro t ht i hi
  have he := (sum_eq_sum_iff_of_le (fun l _ => le r l)).mp same i
    (mem_erase.mpr ⟨hi,mem_univ _⟩)
  exact le_antisymm ((mono (show t ≤ r from ht) i).trans_eq he.symm) (le t i)

theorem load_raise (c : Fin s → ℕ) (j : Fin s) (r : ℕ) :
    load (BCut.raiseAt c j) r = load c r + (if j.val < r then 1 else 0) := by
  have e : (if j.val < r then 1 else 0) =
      ∑ i, if i = j then (if i.val < r then 1 else 0) else 0 := by simp
  rw [load,load,e,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i = j
  · subst i
    simp only [BCut.raiseAt,ite_true]
    split <;> simp
  simp [BCut.raiseAt,h]

end Schubert.KP.TightProof
