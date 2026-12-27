module

public import ThreeGlobal.ExchangeBridge

/-!
# Four equal rectangular conditions

The ambient dimension is N + N. The plane dimension is j + j.
For each flag take j rows of width N − j and pad with j empty rows.
Only the condition at the middle member of the flag is essential.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Four

open Module ThreePlane.Frame

variable {N j : ℕ} {L : Type} [Field L]

def parts (N j : ℕ) : Fin 4 → Fin (j+j) → ℕ :=
  fun _ t => if t.val < j then N-j else 0

def width (N j : ℕ) : ℕ := (N-j) + (N-j)

theorem shape (hj : j ≤ N) : Shape (parts N j) (N+N) (width N j) where
  size := by unfold width; omega
  rows := by
    intro i a b h
    unfold parts
    split_ifs <;> omega
  bound := by
    intro i t
    unfold parts width
    split <;> omega
  area := by
    have h (i : Fin 4) : ∑ t, parts N j i t = j * (N-j) := by
      rw [Fin.sum_univ_add]
      have h₀ (t : Fin j) : parts N j i (Fin.castAdd j t) = N-j :=
        ite_eq_left t.isLt
      have h₁ (t : Fin j) : parts N j i (Fin.natAdd j t) = 0 :=
        ite_eq_right (by simp)
      simp_rw [h₀,h₁]
      simp
    simp_rw [h]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,width]
    ring

abbrev Space (N : ℕ) (L : Type) [Field L] := Submodule L (Fin (N+N) → L)

def Meets (H : Space N L) (G : Fin 4 → Space N L) (j : ℕ) : Prop :=
  finrank L H = j+j ∧ ∀ i, j ≤ finrank L ↥(H ⊓ G i)

theorem solution_iff (hj : j ≤ N) (g : Fin 4 → Frame L (Fin (N+N))) (H : Space N L) :
    Solution g (parts N j) (width N j) H ↔ Meets H (fun i => flag (g i) N) j := by
  have s := shape hj
  constructor
  · rintro ⟨h,d⟩
    refine ⟨h,fun i => ?_⟩
    by_cases z : j = 0
    · exact z ▸ Nat.zero_le _
    let t : Fin (j+j) := ⟨j-1,by omega⟩
    have he : steps g (parts N j) (width N j) i t = flag (g i) N := by
      unfold steps prescribedPivots width parts
      congr 1
      rw [ite_eq_left (show t.val < j by dsimp [t]; omega)]
      dsimp [t]
      omega
    have := d i t
    rw [he,show t.val + 1 = j by dsimp [t]; omega] at this
    exact this
  rintro ⟨h,d⟩
  refine ⟨h,fun i t => ?_⟩
  let A := steps g (parts N j) (width N j) i t
  have ha : finrank L A = width N j + (t.val+1) - parts N j i t :=
    steps_dim g (parts N j) s.size i t
  change t.val + 1 ≤ finrank L ↥(H ⊓ A)
  by_cases ht : t.val < j
  · rw [parts, ite_eq_left ht, width] at ha
    have le : A ≤ flag (g i) N := by
      apply flag_mono
      unfold prescribedPivots
      rw [parts,ite_eq_left ht,width]
      omega
    let U := H ⊓ flag (g i) N
    have hu : j ≤ finrank L U := d i
    have h₁ := Submodule.finrank_sup_add_finrank_inf_eq U A
    have h₂ := Submodule.finrank_mono (show U ⊔ A ≤ flag (g i) N from sup_le inf_le_right le)
    have h₃ := Submodule.finrank_mono (show U ⊓ A ≤ H ⊓ A from inf_le_inf (show U ≤ H from inf_le_left) le_rfl)
    rw [flag_dim] at h₂
    omega
  · rw [parts,ite_eq_right ht,width] at ha
    have h₁ := Submodule.finrank_sup_add_finrank_inf_eq H A
    have h₂ := (H ⊔ A).finrank_le
    simp only [Module.finrank_pi,Fintype.card_fin] at h₂
    omega

end ThreePlane.Exchange.Four
