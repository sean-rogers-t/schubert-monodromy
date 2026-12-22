module

public import Schubert.BKPLocalBox

@[expose] public section

/-!
# The obstruction to a horizontal strip

Call a pair `a < b` a conflict if the lower row ends beyond the old
end of the upper row. Any first box must lie in the upper row of
every conflict. Any last box must lie in the lower row of every
conflict. If either choice exists there is just one conflict,
between adjacent rows, and both choices are forced.
-/

noncomputable section
namespace Schubert.KP.Local
open Presentation Finset
open scoped Classical

variable {k m : ℕ} {x y : Shape k m} {i j : Fin k}

theorem horizontal_rows (hor : ∀ a b, a < b → y.val b ≤ x.val a) :
    firstRows x y = rows x y ∧ lastRows x y = rows x y := by
  constructor
  · exact filter_true_of_mem (fun _ _ a b hab => (hor a b hab).trans (Nat.le_add_right _ _))
  exact filter_true_of_mem (fun _ _ a b hab => (hor a b hab).trans (Nat.le_add_right _ _))

private theorem first_forced {t : Fin k} (ht : t ∈ firstRows x y)
    (hij : i < j) (bad : x.val i < y.val j) : i = t := by
  have h := (mem_first.mp ht).2 i j hij
  by_contra ne
  rw [delta_of_ne ne,add_zero] at h
  exact bad.not_ge h

private theorem last_forced {t : Fin k} (ht : t ∈ lastRows x y)
    (hij : i < j) (bad : x.val i < y.val j) : j = t := by
  have h := (mem_last.mp ht).2 i j hij
  by_contra ne
  rw [delta_of_ne ne,add_zero] at h
  exact bad.not_ge h

theorem conflict_rows (hij : i < j) (bad : x.val i < y.val j)
    (choice : (firstRows x y).Nonempty ∨ (lastRows x y).Nonempty) :
    firstRows x y = {i} ∧ lastRows x y = {j} ∧ j.val = i.val + 1 := by
  have same : (∀ a b, a < b → x.val a < y.val b → a = i) ∨
      (∀ a b, a < b → x.val a < y.val b → b = j) := by
    rcases choice with ⟨t,ht⟩|⟨t,ht⟩
    · exact Or.inl (fun _ _ h g => (first_forced ht h g).trans (first_forced ht hij bad).symm)
    exact Or.inr (fun _ _ h g => (last_forced ht h g).trans (last_forced ht hij bad).symm)
  have size : y.val j ≤ x.val i + 1 := by
    rcases choice with ⟨t,ht⟩|⟨t,ht⟩
    · rw [← first_forced ht hij bad] at ht
      simpa only [delta_self] using (mem_first.mp ht).2 i j hij
    rw [← last_forced ht hij bad] at ht
    simpa only [delta_self] using (mem_last.mp ht).2 i j hij
  have adj (a b) (h : a < b) (g : x.val a < y.val b) : b.val = a.val + 1 := by
    by_contra ne
    let c : Fin k := ⟨a.val+1,by omega⟩
    have ac : a < c := by simp [c,Fin.lt_def]
    have cb : c < b := by change a.val+1 < b.val; omega
    rcases same with left|right
    · have ci := left c b cb ((x.property.1 ac.le).trans_lt g)
      exact ac.ne ((left a b h g).trans ci.symm)
    have cj := right a c ac (g.trans_le (y.property.1 cb.le))
    exact cb.ne (cj.trans (right a b h g).symm)
  have unique (a b) (h : a < b) (g : x.val a < y.val b) : a = i ∧ b = j := by
    have e := adj a b h g
    have f := adj i j hij bad
    rcases same with left|right
    · have := left a b h g
      omega
    have := right a b h g
    omega
  refine ⟨eq_singleton_iff_unique_mem.mpr ⟨mem_first.mpr ⟨?_,?_⟩,
    fun t ht => (first_forced ht hij bad).symm⟩,
    eq_singleton_iff_unique_mem.mpr ⟨mem_last.mpr ⟨?_,?_⟩,
    fun t ht => (last_forced ht hij bad).symm⟩,adj _ _ hij bad⟩
  · exact bad.trans_le (y.property.1 hij.le)
  · intro a b hab
    rcases le_or_gt (y.val b) (x.val a) with h|h
    · exact h.trans (Nat.le_add_right _ _)
    obtain ⟨rfl,rfl⟩ := unique a b hab h
    simpa only [delta_self] using size
  · exact (x.property.1 hij.le).trans_lt bad
  intro a b hab
  rcases le_or_gt (y.val b) (x.val a) with h|h
  · exact h.trans (Nat.le_add_right _ _)
  obtain ⟨rfl,rfl⟩ := unique a b hab h
  simpa only [delta_self] using size

end Schubert.KP.Local
