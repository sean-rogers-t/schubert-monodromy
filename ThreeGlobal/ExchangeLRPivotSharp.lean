module

public import ThreeGlobal.ExchangeLRPivot

/-!
# Sharp upper bound at fixed distance to the two-row boundary

Increase the pivot and any short label simultaneously. The slack
does not change and the extra fusion term is positive whenever
the original degree was positive. No maximality assumption on the
chosen pivot is necessary.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Pivot

private def deficit (h : ℕ) (l : List ℕ) := (l.map fun x => h-x).sum

theorem upper (A h : ℕ) (l : List ℕ) (len : 2 ≤ l.length) (eq : l.sum = A+2*h) :
    count (A :: l) ≤ (h+(l.length-2)).choose (l.length-2) := by
  by_cases large : ∀ x ∈ l, h ≤ x
  · exact (chamber A h l len eq large).le
  push Not at large
  obtain ⟨b,hb,small⟩ := large
  have p := List.perm_cons_erase hb
  have area := p.sum_eq
  rw [List.sum_cons] at area
  have sz := p.length_eq
  rw [List.length_cons] at sz
  have ih := upper (A+1) h ((b+1) :: l.erase b) (by rw [List.length_cons]; omega)
    (by rw [List.sum_cons]; omega)
  rw [List.length_cons,← sz,count_step] at ih
  rw [count_perm (p.cons A)]
  exact (Nat.le_add_left ..).trans ih
termination_by deficit h l
decreasing_by
  have r := (p.map (fun x => h-x)).sum_eq
  simp only [List.map_cons,List.sum_cons] at r
  simp only [deficit,List.map_cons,List.sum_cons]
  omega

theorem sharp (A h : ℕ) (l : List ℕ) (len : 2 ≤ l.length) (eq : l.sum = A+2*h) :
    count (A :: l) = (h+(l.length-2)).choose (l.length-2) ↔
      ∀ x ∈ l, h ≤ x := by
  refine ⟨fun top => ?_,chamber A h l len eq⟩
  have positive : 0 < count (A :: l) := by
    rw [top]
    exact Nat.choose_pos (by omega)
  have bounds := (count_pos_iff (t := A :: l) (w := A+h)
    (by rw [List.sum_cons]; omega)).mp positive
  intro b hb
  by_contra! small
  have p := List.perm_cons_erase hb
  have area := p.sum_eq
  rw [List.sum_cons] at area
  have sz := p.length_eq
  rw [List.length_cons] at sz
  have more : 0 < count ((A+b+2) :: l.erase b) := by
    apply (count_pos_iff (w := A+h+1) (by rw [List.sum_cons]; omega)).mpr
    rw [List.forall_mem_cons]
    refine ⟨by omega, fun x hx => ?_⟩
    exact (bounds x (List.mem_cons_of_mem _ (p.mem_iff.mpr
      (List.mem_cons_of_mem _ hx)))).trans (Nat.le_succ _)
  have u := upper (A+1) h ((b+1) :: l.erase b) (by rw [List.length_cons]; omega)
    (by rw [List.sum_cons]; omega)
  rw [List.length_cons,← sz,count_step,← count_perm (p.cons A),top] at u
  omega

end ThreePlane.Compute.LR.Pivot
