module

public import ThreeGlobal.ExchangeLRFactorIndex

/-! Change position types without forgetting repeated or empty conditions. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Slice

open Module ThreePlane.Frame ThreePlane.Duality ThreePlane.Bridge ThreePlane.Exchange
open Diag PairSystem
variable {ι κ : Type} {k n m : ℕ} {F : ι → Mat n n} {a : ι → Fin k → ℕ}

open Product

theorem rearrange {b : κ → Fin k → ℕ} [Fintype ι] [Fintype κ]
    (s : Shape a n m) (e : ι ≃ κ) (same : ∀ i, b (e i) = a i) :
    Shape b n m ∧ genericDegree ℚ n m a = genericDegree ℚ n m b := by
  have r : Shape b n m := by
    refine ⟨s.size,?_,?_,?_⟩
    · intro i
      obtain ⟨j,rfl⟩ := e.surjective i
      rw [same]
      exact s.rows _
    · intro i
      obtain ⟨j,rfl⟩ := e.surjective i
      rw [same]
      exact s.bound _
    rw [← s.area]
    exact (Fintype.sum_equiv e _ _ fun i => by rw [same]).symm
  obtain ⟨_,G,_,_,hg⟩ := joint (ι := Empty) (κ := κ) (n := n)
  have hf : Tangent.Free (G ∘ e) := by
    have h : AlgebraicIndependent ℚ (entries G) := hg
    exact h.comp (fun z : ι × Fin n × Fin n => (e z.1,z.2))
      (by rintro ⟨i,u⟩ ⟨j,v⟩ h; simpa using h)
  have eq : planes (G ∘ e) a m = planes G b m := by
    ext H
    refine and_congr Iff.rfl ⟨fun x i => ?_,fun y i => ?_⟩
    · obtain ⟨j,rfl⟩ := e.surjective i
      rw [same]
      exact x j
    rw [← same i]
    exact y (e i)
  refine ⟨r,?_⟩
  rw [← (degree s hf).2,← (degree r hg).2,eq]

variable {l r : List (Part k m)}

theorem top_plus (x : Part k m) (e : size x + (l.map size).sum = k*m) :
    top (x :: l) = genericDegree ℚ (k+m) m (plus (get x) (labels l)) := by
  have h : ((x :: l).map size).sum = k*m := e
  rw [top,ite_eq_left h]
  refine (rearrange (labels_shape h) (finSuccEquiv l.length) ?_).2
  intro i
  cases i using Fin.cases <;> rfl

def appendIndex (l r : List (Part k m)) :
    Fin l.length ⊕ Fin r.length ≃ Fin (l ++ r).length :=
  finSumFinEquiv.trans (finCongr List.length_append.symm)

theorem append_label (l r : List (Part k m)) (i : Fin l.length ⊕ Fin r.length) :
    labels (l ++ r) (appendIndex l r i) = Sum.elim (labels l) (labels r) i := by
  cases i with
  | inl j =>
    simp [labels,appendIndex,List.getElem_append_left]
  | inr j =>
    simp [labels,appendIndex,List.getElem_append_right]

theorem top_append (e : (l.map size).sum + (r.map size).sum = k*m) :
    Shape (Sum.elim (labels l) (labels r)) (k+m) m ∧
    top (l ++ r) = genericDegree ℚ (k+m) m (Sum.elim (labels l) (labels r)) := by
  have h : ((l ++ r).map size).sum = k*m := by rw [List.map_append,List.sum_append,e]
  rw [top,ite_eq_left h]
  apply rearrange (labels_shape h) (appendIndex l r).symm
  intro i
  simpa using (append_label l r ((appendIndex l r).symm i)).symm

end ThreePlane.Compute.LR.Slice
