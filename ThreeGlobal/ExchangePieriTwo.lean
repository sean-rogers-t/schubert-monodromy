module

public import ThreeGlobal.ExchangePieriProjective

/-!
# Removing full-height columns for the two-plane problem

Write the i-th input as (bᵢ + dᵢ,bᵢ). Every solution lies in the
intersection W of the final flag steps. There it meets the spaces
Aᵢ cut out by the first flag steps. All dimension inequalities below
hold for arbitrary flags, including non-transverse configurations.
-/

@[expose] public section
namespace ThreePlane.Compute.Pieri

open Module ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge ThreePlane.Place
open ThreePlane.Duality

variable {K E ι : Type} [Field K] [Field E] [Fintype ι] {m n : ℕ}
    {a : ι → Fin 2 → ℕ}

/-- Residual width after removing the height-two columns. -/
def width (m : ℕ) (a : ι → Fin 2 → ℕ) := m - ∑ i, a i 1

/-- Number of height-one columns in one input. -/
def weight (a : ι → Fin 2 → ℕ) (i : ι) := a i 0 - a i 1

def active (a : ι → Fin 2 → ℕ) := Finset.univ.filter fun i => 0 < weight a i

@[simp] theorem mem_active {i : ι} : i ∈ active a ↔ 0 < weight a i := by
  simp [active]

theorem weight_add (s : Shape a n m) (i : ι) : weight a i + a i 1 = a i 0 :=
  Nat.sub_add_cancel (s.rows i (by decide : (0 : Fin 2) ≤ 1))

theorem areas (s : Shape a n m) :
    width m a + ∑ i, a i 1 = m ∧ ∑ i, weight a i = 2 * width m a := by
  have ar := s.area
  simp only [Fin.sum_univ_two,Finset.sum_add_distrib] at ar
  have e : (∑ i, weight a i) + ∑ i, a i 1 = ∑ i, a i 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => weight_add s i
  unfold width
  omega

noncomputable section

abbrev Space (E : Type) [Field E] (n : ℕ) := Submodule E (Fin n → E)

def common (g : ι → Frame E (Fin n)) (a : ι → Fin 2 → ℕ) (m : ℕ) : Space E n :=
  Finset.univ.inf fun i => steps g a m i 1

def cut (g : ι → Frame E (Fin n)) (a : ι → Fin 2 → ℕ) (m : ℕ) (i : ι) : Space E n :=
  common g a m ⊓ steps g a m i 0

def Meets (U V : Space E n) : Prop := ∃ x ∈ U, x ∈ V ∧ x ≠ 0

variable {g : ι → Frame E (Fin n)} {H A B : Space E n}

theorem meets_iff : Meets A B ↔ 1 ≤ finrank E ↥(A ⊓ B) := by
  rw [show (1 ≤ finrank E ↥(A ⊓ B)) ↔ finrank E ↥(A ⊓ B) ≠ 0 from
    Nat.one_le_iff_ne_zero, Ne,Submodule.finrank_eq_zero]
  constructor
  · rintro ⟨x,hA,hB,hx⟩ e
    have h : x ∈ A ⊓ B := ⟨hA,hB⟩
    exact hx (Submodule.mem_bot E |>.mp (e ▸ h))
  intro h
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨x,hx.1,hx.2,hne⟩

theorem common_le (g : ι → Frame E (Fin n)) (a : ι → Fin 2 → ℕ) (m : ℕ) (i : ι) :
    common g a m ≤ steps g a m i 1 :=
  Finset.inf_le (Finset.mem_univ _)

theorem common_dim (s : Shape a n m) (g : ι → Frame E (Fin n)) :
    width m a + 2 ≤ finrank E (common g a m) := by
  have e : n ≤ finrank E (common g a m) + ∑ i, a i 1 := by
    apply ambient_bound _ (fun i => a i 1)
    intro i
    rw [steps_dim _ _ s.size,prescribedPivots]
    have := s.size
    simp
    omega
  have := s.size
  have := (areas s).1
  omega

theorem cut_le (g : ι → Frame E (Fin n)) (a : ι → Fin 2 → ℕ) (m : ℕ) (i : ι) :
    cut g a m i ≤ common g a m := inf_le_left

theorem cut_dim (s : Shape a n m) (g : ι → Frame E (Fin n)) (i : ι) :
    finrank E (common g a m) ≤ finrank E (cut g a m i) + weight a i + 1 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (common g a m) (steps g a m i 0)
  have l := Submodule.finrank_mono
    (show common g a m ⊔ steps g a m i 0 ≤ steps g a m i 1 from
      sup_le (common_le _ _ _ _) (steps_mono g a s.rows s.bound i (by decide)))
  rw [steps_dim _ _ s.size,prescribedPivots] at h l
  have := weight_add s i
  have := s.bound i 0
  unfold cut
  simp only [Fin.val_zero,Fin.val_one] at h l
  omega

theorem solution_iff :
    Solution g a m H ↔ finrank E H = 2 ∧ H ≤ common g a m ∧ ∀ i, Meets H (cut g a m i) := by
  constructor
  · rintro ⟨dim,h⟩
    have small : H ≤ common g a m := by
      apply Finset.le_inf
      intro i _
      have w := Submodule.eq_of_le_of_finrank_le inf_le_left (dim.trans_le (h i 1))
      exact w.symm.le.trans inf_le_right
    refine ⟨dim,small,fun i => meets_iff.mpr ?_⟩
    rw [cut,← inf_assoc,inf_eq_left.mpr small]
    exact h i 0
  rintro ⟨dim,small,test⟩
  refine ⟨dim,fun i r => ?_⟩
  rcases (show r = 0 ∨ r = 1 by omega) with h | h <;> subst r
  · have b := meets_iff.mp (test i)
    rwa [cut,← inf_assoc,inf_eq_left.mpr small] at b
  rw [inf_eq_left.mpr (small.trans (common_le _ _ _ i)),dim]
  exact le_rfl

theorem solution_of_active (s : Shape a n m) (dim : finrank E H = 2)
    (small : H ≤ common g a m) (test : ∀ i ∈ active a, Meets H (cut g a m i)) :
    Solution g a m H := by
  refine solution_iff.mpr ⟨dim,small,fun i => ?_⟩
  by_cases hi : i ∈ active a
  · exact test i hi
  have z : weight a i = 0 := Nat.eq_zero_of_not_pos (mt mem_active.mpr hi)
  have d := cut_dim s g i
  have h := Submodule.finrank_sup_add_finrank_inf_eq H (cut g a m i)
  have l := Submodule.finrank_mono
    (show H ⊔ cut g a m i ≤ common g a m from sup_le small (cut_le _ _ _ _))
  exact meets_iff.mpr (by omega)

end
end ThreePlane.Compute.Pieri
