module

public import ThreeGlobal.ExchangeComplexityExact

/-!
# A matching lower bound for the exact-height tensor

Each complete build includes one horizontal sweep on every partition
shorter than the rectangle, for every seed. These sweeps alone imply
the lower bound at positive height. The empty rectangle uses its seed.
This concerns the table construction if requested, irrespective of which
solver route is chosen or whether the first lookup forces the table.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Atlas.Exact

variable {k m : ℕ}

private theorem folded_lower {A : Type} (xs : List (Part k m)) (f : Part k m → A × ℕ)
    (acc : Std.HashMap (List ℕ) A × ℕ) {b : ℕ} (lb : ∀ y, b ≤ (f y).2) :
    acc.2 + xs.length * b ≤ (xs.foldl (fun u p =>
      let v := f p
      (u.1.insert (key p) v.1,u.2 + v.2)) acc).2 := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,List.length_cons,Nat.succ_mul]
    apply le_trans _ (ih _)
    dsimp only
    have := lb x
    omega

theorem fill_preserves (xs : List (Part k m)) (f : Part k m → Vector × ℕ)
    (acc : Table × ℕ) : acc.2 ≤ (fill xs f acc).2 := by
  simpa only [Nat.mul_zero,Nat.add_zero,fill] using
    folded_lower xs f acc (fun _ => Nat.zero_le _)

theorem backward_preserves (I : Index k m) (ps : List (Part k m))
    (a : ℕ) (ha : a ≤ k) (acc : Table × ℕ) :
    acc.2 ≤ (backward I ps a ha acc).2 := by
  induction a generalizing acc with
  | zero => exact le_rfl
  | succ a ih =>
    rw [backward]
    apply le_trans _ (ih _ _)
    exact fill_preserves ps _ (∅,acc.2)

theorem transport_lower (I : Index k m) (r : Fin k) (T : Table) :
    (band I r.val).length * ((k+1)*(k+m).choose k) ≤ (transport I r T).2 := by
  apply le_trans _ (backward_preserves I (band I r.val) r.val r.isLt.le
    (forward I (band I r.val) T))
  rw [← Nat.zero_add ((band I r.val).length * _)]
  exact folded_lower (band I r.val) (fun p => (Sweep.horizontal I (entry T p),Sweep.visits I))
    (∅,0) (fun _ => (Sweep.visits_eq I).ge)

theorem rows_lower (I : Index k m) (x : Part k m) (a : ℕ) (ha : a ≤ k) :
    1 + prior I a * ((k+1)*(k+m).choose k) ≤ (rows I x a ha).2 := by
  induction a with
  | zero => simp [rows,prior,below]
  | succ a ih =>
    rw [rows,prior_succ,Nat.add_mul,← Nat.add_assoc]
    apply (Nat.add_le_add (ih (Nat.le_of_succ_le ha))
      (transport_lower I ⟨a,ha⟩ (rows I x a (Nat.le_of_succ_le ha)).1)).trans
    let acc := rows I x a (Nat.le_of_succ_le ha)
    let S := transport I ⟨a,ha⟩ acc.1
    exact fill_preserves (band I (a+1)) (project I x ⟨a,ha⟩ S.1) (acc.1,acc.2 + S.2)

/-- Every materialized table has this many charged visits at a minimum. -/
theorem tensor_floor (I : Index k m) :
    (k+1) * (k+m).choose k ^ 2 * Hybrid.width k m ≤ (build I).2 := by
  have h : 0 + I.items.length * (1 + prior I k * ((k+1)*(k+m).choose k)) ≤
      (build I).2 :=
    folded_lower I.items (fun x => rows I x k le_rfl) (∅,0) (fun x => rows_lower I x k le_rfl)
  rw [Nat.zero_add,I.items_eq,parts_length] at h
  apply le_trans _ h
  cases k with
  | zero => simp [Hybrid.width]
  | succ k =>
    rw [prior_positive]
    exact (le_of_eq (by ring : (k+1+1) * (k+1+m).choose (k+1) ^ 2 * Hybrid.width (k+1) m =
      (k+1+m).choose (k+1) * (Hybrid.width (k+1) m * ((k+1+1)*(k+1+m).choose (k+1))))).trans
      (Nat.mul_le_mul_left _ (Nat.le_add_left ..))

theorem tensor_bounds (I : Index k m) :
    (k+1) * (k+m).choose k ^ 2 * Hybrid.width k m ≤ (build I).2 ∧
      (build I).2 ≤ (2*k+1) * (k+m).choose k ^ 2 * Hybrid.width k m :=
  ⟨tensor_floor I,(tensor I).2⟩

end ThreePlane.Compute.LR.Product.Atlas.Exact
