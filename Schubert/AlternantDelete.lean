module

public import Schubert.AlternantBasic

@[expose] public section

/-!
# Complete symmetric polynomials after deleting variables

In a multiset of degree n+1 containing j, erase one copy of j. This
gives every multiset of degree n exactly once. Restricting the
multisets to avoid an earlier set of deleted variables commutes with
the operation whenever j is new.
-/

noncomputable section
namespace Schubert.Alternant
open MvPolynomial Finset

/-- Complete homogeneous functions, extended by zero below degree zero. -/
def h (k r d : ℕ) : MvPolynomial (Fin k) ℤ :=
  if d ≤ r then hsymm (Fin k) ℤ (r-d) else 0

namespace Delete

variable {k : ℕ}

def pool (A : Finset (Fin k)) (n : ℕ) : Finset (Sym (Fin k) n) :=
  univ.filter (fun s => ∀ j ∈ A, j ∉ s)

theorem mem {A : Finset (Fin k)} {n : ℕ} {s : Sym (Fin k) n} :
    s ∈ pool A n ↔ ∀ j ∈ A, j ∉ s := by
  simp [pool]

def term {n : ℕ} (s : Sym (Fin k) n) : MvPolynomial (Fin k) ℤ :=
  (s.val.map X).prod

def rest (A : Finset (Fin k)) (n : ℕ) := ∑ s ∈ pool A n, term s

theorem rest_empty (n : ℕ) : rest (∅ : Finset (Fin k)) n = hsymm (Fin k) ℤ n := by
  simp [rest,pool,term,hsymm]

theorem rest_zero (A : Finset (Fin k)) : rest A 0 = 1 := by
  have eq : pool A 0 = univ := by
    ext s
    simp only [mem,mem_univ,iff_true]
    intro j _
    exact fun h => by
      have hm : j ∈ s.val := h
      rw [Multiset.card_eq_zero.mp s.property] at hm
      exact Multiset.notMem_zero _ hm
  rw [rest,eq]
  exact hsymm_zero (Fin k) ℤ

theorem rest_last (i : Fin k) (r : ℕ) : rest (univ.erase i) r = X i ^ r := by
  have eq : pool (univ.erase i) r = {Sym.replicate r i} := by
    ext s
    rw [mem,mem_singleton,Sym.eq_replicate_iff]
    constructor
    · intro h b hb
      exact Classical.byContradiction fun ne => h b (mem_erase.mpr ⟨ne,mem_univ _⟩) hb
    · intro h b hb hs
      exact (mem_erase.mp hb).1 (h b hs)
  simp [rest,eq,term,Sym.coe_replicate]

theorem without (A : Finset (Fin k)) (j : Fin k) (r : ℕ) :
    (pool A r).filter (fun s => j ∉ s) = pool (insert j A) r := by
  ext s
  simp only [mem_filter,mem,forall_mem_insert]
  exact and_comm

theorem with_one {A : Finset (Fin k)} {j : Fin k} (hj : j ∉ A) (n : ℕ) :
    X j * rest A n = ∑ s ∈ (pool A (n+1)).filter (fun s => j ∈ s), term s := by
  rw [rest,mul_sum]
  refine sum_bij (fun s _ => Sym.cons j s) ?_ ?_ ?_ ?_
  · intro s hs
    refine mem_filter.mpr ⟨mem.mpr ?_,Sym.mem_cons_self _ _⟩
    intro b hb h
    rcases Sym.mem_cons.mp h with rfl | h
    · exact hj hb
    · exact mem.mp hs b hb h
  · intro s _ t _ eq
    exact (Sym.cons_inj_right _ _ _).mp eq
  · intro s hs
    obtain ⟨hs,hsj⟩ := mem_filter.mp hs
    obtain ⟨t,rfl⟩ := Sym.exists_cons_of_mem hsj
    exact ⟨t,mem.mpr fun b hb h => mem.mp hs b hb (Sym.mem_cons_of_mem h),rfl⟩
  · intro s _
    change X j * term s = (((Sym.cons j s : Sym (Fin k) (n+1)) : Multiset (Fin k)).map X).prod
    rw [Sym.coe_cons,Multiset.map_cons,Multiset.prod_cons]
    rfl

theorem remove {A : Finset (Fin k)} {j : Fin k} (hj : j ∉ A) (n : ℕ) :
    rest (insert j A) (n+1) = rest A (n+1) - X j * rest A n := by
  rw [eq_sub_iff_add_eq,add_comm,with_one hj,rest,← without]
  exact sum_filter_add_sum_filter_not (pool A (n+1)) (fun s => j ∈ s) term

def shifted (A : Finset (Fin k)) (r d : ℕ) : MvPolynomial (Fin k) ℤ :=
  if d ≤ r then rest A (r-d) else 0

theorem shifted_remove {A : Finset (Fin k)} {j : Fin k} (hj : j ∉ A) (r d : ℕ) :
    shifted (insert j A) r d = shifted A r d - X j * shifted A r (d+1) := by
  rcases lt_trichotomy d r with lt | rfl | gt
  · have eq : r-d = r-(d+1)+1 := by omega
    rw [shifted,shifted,shifted,ite_eq_left lt.le,ite_eq_left lt.le,ite_eq_left (show d+1 ≤ r from lt),eq,remove hj]
  · simp [shifted,rest_zero]
  · simp [shifted,not_le_of_gt gt,show ¬d+1 ≤ r by omega]

end Delete
end Schubert.Alternant
