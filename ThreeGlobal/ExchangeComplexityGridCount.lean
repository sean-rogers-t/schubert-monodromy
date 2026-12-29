module

public import ThreeGlobal.ExchangeComplexityTicket

/-! A finite box of partitions in a fixed grade, with no quotient counting. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Atlas.Suffix

def profile (R ℓ : ℕ) := {μ : Fin R → ℕ // Antitone μ ∧ ∑ i, μ i = ℓ}

variable {R ℓ q : ℕ}

/-- The tail occupies disjoint intervals of width q+1 meeting at endpoints.
The largest row absorbs the remainder. -/
def tail (x : Fin R → Fin (q+1)) (i : Fin R) := (R-1-i.val)*q + (x i).val

theorem tail_le (x : Fin R → Fin (q+1)) (i : Fin R) : tail x i ≤ R*q := by
  have h := Nat.mul_le_mul_right q (show R-1-i.val + 1 ≤ R by omega)
  rw [Nat.add_mul,one_mul] at h
  unfold tail
  omega

theorem tail_order (x : Fin R → Fin (q+1)) : Antitone (tail x) := by
  intro i j ij
  rcases eq_or_lt_of_le ij with e|lt
  · exact le_of_eq (congrArg _ e.symm)
  have h := Nat.mul_le_mul_right q
    (show R-1-j.val + 1 ≤ R-1-i.val by omega)
  rw [Nat.add_mul,one_mul] at h
  unfold tail
  omega

def grid (room : (R+1)^2*q ≤ ℓ) : (Fin R → Fin (q+1)) ↪ profile (R+1) ℓ where
  toFun x := by
    have small : ∑ i, tail x i ≤ R*(R*q) := by
      apply le_trans (Finset.sum_le_sum fun i _ => tail_le x i)
      simp
    have b : ∑ i, tail x i + R*q ≤ ℓ := by
      apply le_trans _ room
      apply (Nat.add_le_add_right small _).trans
      rw [← Nat.succ_mul,← Nat.mul_assoc,pow_two]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ R))
    refine ⟨Fin.cons (α := fun _ => ℕ) (ℓ - ∑ i, tail x i) (tail x),?_,?_⟩
    · intro i j le
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact le_rfl
        | succ j =>
          rw [Fin.cons_succ,Fin.cons_zero]
          exact (tail_le x j).trans (by omega)
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (not_le.mpr (Fin.succ_pos i) le).elim
        | succ j =>
          rw [Fin.cons_succ,Fin.cons_succ]
          exact tail_order x (Fin.succ_le_succ_iff.mp le)
    rw [Fin.sum_univ_succ,Fin.cons_zero]
    simp only [Fin.cons_succ]
    omega
  inj' := by
    intro x y h
    funext i
    have e := congrArg (fun z : profile (R+1) ℓ => z.val i.succ) h
    change Fin.cons (α := fun _ => ℕ) (ℓ - ∑ i, tail x i) (tail x) i.succ =
      Fin.cons (α := fun _ => ℕ) (ℓ - ∑ i, tail y i) (tail y) i.succ at e
    rw [Fin.cons_succ,Fin.cons_succ] at e
    exact Fin.ext (Nat.add_left_cancel e)

/-- A lower bound uniform in the rank and in the grade. -/
theorem grid_count {s : ℕ} (pos : 0 < R) (f : Nonempty (profile R ℓ ↪ Fin s)) :
    (ℓ / R^2 + 1)^(R-1) ≤ s := by
  cases R with
  | zero => omega
  | succ R =>
    obtain ⟨e⟩ := f
    have room := Nat.mul_div_le ℓ ((R+1)^2)
    have bound := Fintype.card_le_of_embedding ((grid room).trans e)
    simpa only [Fintype.card_fun,Fintype.card_fin,Nat.add_sub_cancel] using bound

end ThreePlane.Compute.LR.Product.Atlas.Suffix
