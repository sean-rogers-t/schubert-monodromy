module

public import ThreeGlobal.ExchangeLRDistinct
public import ThreeGlobal.ExchangeLRMarginsAction

/-! A single nontrivial symmetric-action parameter recovers any
labeled subset count with positive weights and 0 < target ≤ sum. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Margins

private theorem strict {xs : List ℕ} (len : 2 ≤ xs.length)
    (pos : ∀ x ∈ xs, 0 < x) (x : ℕ) (mem : x ∈ xs) : x < xs.sum := by
  have p := List.perm_cons_erase mem
  have h := p.length_eq
  rw [List.length_cons] at h
  have z : xs.erase x ≠ [] := fun e => by rw [e,List.length_nil] at h; omega
  obtain ⟨y,t,eq⟩ := List.exists_cons_of_ne_nil z
  have hy := pos y (p.mem_iff.mpr (by rw [eq]; simp))
  rw [p.sum_eq,eq,List.sum_cons,List.sum_cons]
  omega

theorem interior (l : List ℕ) (t : ℕ) (pos : 0 < t) (ht : t ≤ l.sum) :
    ∀ x ∈ weights l t, 0 < x ∧ x < (caps l t).sum := by
  have nn : 0 < l.length := by cases l <;> simp_all
  have gt := scale_gt l
  have f : 0 < first l t := Nat.mul_pos (by omega) (by omega)
  obtain ⟨total,b⟩ := balanced l t ht
  have len : 2 ≤ (caps l t).length := by
    rw [caps,columns_length,encoding,tag_length]
    omega
  intro x hx
  simp [weights] at hx
  rcases hx with e|mem|e
  · omega
  · exact ⟨(caps_mod _ _ _ mem).1,strict len (fun _ h => (caps_mod _ _ _ h).1) x mem⟩
  omega

theorem many (l : List ℕ) (t : ℕ) (pos : 0 < t) (ht : t ≤ l.sum) :
    1 < count (weights l t) := by
  have nn : 0 < l.length := by cases l <;> simp_all
  have area : (weights l t).sum = 2 * (caps l t).sum := by
    have h := (balanced l t ht).1
    simp [weights]
    omega
  apply (count_many_iff area).mpr
  have ok := interior l t pos ht
  refine ⟨?_,fun x hx => (ok x hx).2⟩
  have e : ((weights l t).filter (0 < ·)) = weights l t :=
    List.filter_eq_self.mpr fun x hx => decide_eq_true (ok x hx).1
  rw [e,nlabels]
  omega

/-- This is an arithmetic reduction. Its polynomial binary size follows
from nlabels and width_bound. No machine cost model is required here. -/
theorem metric (l : List ℕ) (t : ℕ) (positive : ∀ x ∈ l, 0 < x)
    (pos : 0 < t) (ht : t ≤ l.sum) :
    let m := (caps l t).sum
    let w := weights l t
    w.Nodup ∧ w.length = 2*l.length+3 ∧ (∀ x ∈ w, 0 < x ∧ x < m) ∧
    m ≤ (2*l.length).factorial * 2^(l.length+1) * (5^l.length * (l.sum+t+2)) ∧
    ∃ D, 1 < D ∧ algorithm 2 m (w.map fun a => [a]) = .positive D [(D,1)] ∧
      extract l D = subsets l t := by
  have h := (balanced l t ht).1
  have eq : count (weights l t) = Nat.card (Tables (first l t) (caps l t)) :=
    (reduction _ _ _ h).1
  have high := many _ _ pos ht
  rw [eq] at high
  refine ⟨distinct _ _ positive pos ht,nlabels ..,interior _ _ pos ht,width_bound ..,
    _,high,?_,extract_eq l t⟩
  have ans := (answer _ _ _ h).2
  rw [ite_eq_right (by omega)] at ans
  exact ans

end ThreePlane.Compute.LR.Margins
