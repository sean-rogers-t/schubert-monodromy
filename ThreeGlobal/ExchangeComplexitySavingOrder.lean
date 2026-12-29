module

public import ThreeGlobal.ExchangeComplexitySaving

/-!
# Evaluate the distinct-row bound by one sort

The same descending list works at every meeting center, including
zero and full height. The threshold bound is attained by a set of
distinct rows even when there are ties at the cutoff.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Separation.Saving

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality ThreePlane.Bridge
open ThreePlane.Exchange.Wreath ThreePlane.Place

variable {ι : Type} {k m n a d : ℕ} {p : ι → Fin k → ℕ} {z : VectorZ ι n}

/-- Sort once per input partition. -/
@[noinline] def ordered (v : Fin k → ℕ) : List ℕ :=
  ((List.finRange k).map (weight v)).mergeSort fun x y => y ≤ x

theorem ordered_length (v : Fin k → ℕ) : (ordered v).length = k := by
  simp [ordered]

theorem sorted (v : Fin k → ℕ) : (ordered v).Pairwise (fun x y => y ≤ x) := by
  simpa only [ordered,decide_eq_true_eq] using
    List.pairwise_mergeSort (le := fun x y : ℕ => y ≤ x)
      (fun _ _ _ h g => by simp at *; omega) (fun a b => by simp; omega)
      ((List.finRange k).map (weight v))

private theorem mapped (v : Fin k → ℕ) (l : List (Fin k))
    (nd : l.Nodup) (len : l.length = a) :
    ∃ f : Fin a ↪ Fin k, (l.map (weight v)).sum = ∑ j, weight v (f j) := by
  subst a
  refine ⟨⟨l.get,nd.injective_get⟩,?_⟩
  rw [← List.ofFn_getElem_eq_map,Fin.sum_ofFn]
  rfl

theorem prefix_rows (v : Fin k → ℕ) (ha : a ≤ k) :
    ∃ f : Fin a ↪ Fin k, ((ordered v).take a).sum = ∑ j, weight v (f j) := by
  let rs := (List.finRange k).mergeSort fun x y => weight v y ≤ weight v x
  have same : rs.map (weight v) = ordered v :=
    List.map_mergeSort (fun _ _ _ _ => rfl)
  have perm : rs.Perm (List.finRange k) := List.mergeSort_perm _ _
  have nd : rs.Nodup := perm.nodup_iff.mpr (List.nodup_finRange _)
  have len : rs.length = k := perm.length_eq.trans List.length_finRange
  rw [← same,← List.map_take]
  exact mapped v _ nd.take (by rw [List.length_take,len,min_eq_left ha])

private theorem price_list (v : Fin k → ℕ) (a t : ℕ) :
    price v a t = a*t + ((ordered v).map (fun x => x - t)).sum := by
  have same : (ordered v).Perm ((List.finRange k).map (weight v)) := List.mergeSort_perm _ _
  rw [price,(same.map (fun x => x - t)).sum_eq,List.map_map,← List.toFinset_finRange k,
    List.sum_toFinset _ (List.nodup_finRange k)]
  rfl

private theorem split_level (u w : List ℕ) (s : (u++w).Pairwise (fun x y => y ≤ x)) :
    ∃ t, (t = 0 ∨ t ∈ w) ∧ (∀ x ∈ u, t ≤ x) ∧ (∀ x ∈ w, x ≤ t) := by
  cases w with
  | nil => exact ⟨0,Or.inl rfl,fun _ _ => Nat.zero_le _,by simp⟩
  | cons x xs =>
    obtain ⟨_,r,h⟩ := List.pairwise_append.mp s
    refine ⟨x,Or.inr List.mem_cons_self,fun y hy => h y hy x List.mem_cons_self,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|e
    · exact le_rfl
    exact (List.pairwise_cons.mp r).1 y e

private theorem split_price (u w : List ℕ) (t : ℕ)
    (high : ∀ x ∈ u, t ≤ x) (low : ∀ x ∈ w, x ≤ t) :
    u.length*t + ((u++w).map (fun x => x - t)).sum = u.sum := by
  have zero : (w.map (fun x => x - t)).sum = 0 := by
    induction w with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,Nat.sub_eq_zero_of_le (low x List.mem_cons_self),
        Nat.zero_add]
      exact ih (fun y hy => low y (List.mem_cons_of_mem _ hy))
  rw [List.map_append,List.sum_append,zero,Nat.add_zero]
  induction u with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons,List.sum_cons]
    have := high x List.mem_cons_self
    specialize ih (fun y hy => high y (List.mem_cons_of_mem _ hy))
    omega

theorem cap_eq (v : Fin k → ℕ) (ha : a ≤ k) :
    cap v a = ((ordered v).take a).sum := by
  apply le_antisymm
  · let u := (ordered v).take a
    let w := (ordered v).drop a
    have eq : u ++ w = ordered v := List.take_append_drop _ _
    have len : u.length = a := by simp [u,ordered_length,min_eq_left ha]
    obtain ⟨t,ht,high,low⟩ := split_level u w (by rw [eq]; exact sorted v)
    have mem : t ∈ thresholds v := by
      rcases ht with rfl|h
      · exact Finset.mem_insert_self ..
      have h' : t ∈ ordered v := eq ▸ List.mem_append_right u h
      rw [ordered,List.mem_mergeSort] at h'
      obtain ⟨j,_,e⟩ := List.mem_map.mp h'
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,e⟩)
    apply (cap_le v a t mem).trans_eq
    rw [price_list]
    conv_lhs => rw [← eq]
    have p := split_price u w t high low
    rw [len] at p
    exact p
  obtain ⟨f,h⟩ := prefix_rows v ha
  exact h.le.trans (distinct_le v f)

end ThreePlane.Compute.LR.Separation.Saving
