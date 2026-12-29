module

public import ThreeGlobal.ExchangeComplexitySuffixPieri
public import ThreeGlobal.ExchangeComplexityGridCount

/-!
# Complementary shapes in products of columns

The shape after ℓ columns is the complement, in the rectangle of width ℓ,
of a partition of ℓ into at most R parts. Removing one corner from this
partition exhibits a predecessor contributing by vertical Pieri.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Atlas.Suffix

variable {ℓ R B : ℕ}

theorem part_bound (μ : profile R ℓ) (i : Fin R) : μ.val i ≤ ℓ :=
  (Finset.single_le_sum (f := μ.val) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans_eq μ.property.2

theorem corner (μ : profile R (ℓ+1)) :
    ∃ ν : profile R ℓ, ∀ i, ν.val i ≤ μ.val i ∧ μ.val i ≤ ν.val i + 1 := by
  let s := Finset.univ.filter fun i => 0 < μ.val i
  have ns : s.Nonempty := by
    by_contra e
    have zero (i) : μ.val i = 0 :=
      Nat.eq_zero_of_not_pos (fun h => e ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)
    have h := μ.property.2
    simp [zero] at h
  obtain ⟨p,hp,largest⟩ := Finset.exists_max_image s id ns
  have nz := (Finset.mem_filter.mp hp).2
  let f := fun i => if i = p then μ.val i - 1 else μ.val i
  have anti : Antitone f := by
    intro i j ij
    have h := μ.property.1 ij
    by_cases e : i = p
    · subst i
      by_cases eq : j = p
      · subst j; exact le_rfl
      have bad : ¬0 < μ.val j := fun pos => eq (le_antisymm
        (largest j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos⟩)) ij)
      simp only [f,ite_eq_right eq,ite_eq_left rfl]
      omega
    simp only [f,ite_eq_right e]
    split <;> omega
  have plus (i) : f i + (if i = p then 1 else 0) = μ.val i := by
    unfold f
    split
    next e => subst i; omega
    omega
  have sum : ∑ i, f i = ℓ := by
    have e := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => plus i)
    rw [Finset.sum_add_distrib,μ.property.2] at e
    simpa using e
  refine ⟨⟨f,anti,sum⟩,fun i => ?_⟩
  change f i ≤ μ.val i ∧ μ.val i ≤ f i + 1
  unfold f
  split <;> omega

/-- Complement inside width ℓ, with the result stored at any larger width. -/
def output (hB : ℓ ≤ B) (μ : profile R ℓ) : Part R B :=
  ofRows (fun i => ℓ - μ.val i.rev)
    (fun _ _ h => Nat.sub_le_sub_left (μ.property.1 (Fin.rev_le_rev.mpr h)) _)
    (fun _ => (Nat.sub_le ..).trans hB)

theorem output_injective (hB : ℓ ≤ B) : Function.Injective (output (R := R) hB) := by
  intro μ ν h
  apply Subtype.ext
  funext i
  have eq : ℓ - μ.val i.rev.rev = ℓ - ν.val i.rev.rev := congrFun (congrArg get h) i.rev
  rw [Fin.rev_rev] at eq
  have := part_bound μ i
  have := part_bound ν i
  omega

theorem output_size (pos : 0 < R) (hB : ℓ ≤ B) (μ : profile R ℓ) :
    size (output hB μ) = (R-1)*ℓ := by
  have g (i : Fin R) : get (output hB μ) i + μ.val i.rev = ℓ :=
    Nat.sub_add_cancel (part_bound μ _)
  have s : ∑ i : Fin R, μ.val i.rev = ℓ :=
    (Equiv.sum_comp Fin.revPerm μ.val).trans μ.property.2
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => g i)
  rw [Finset.sum_add_distrib,s,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at e
  have u : (R-1)*ℓ+ℓ = R*ℓ := by rw [← Nat.succ_mul,show (R-1).succ = R by omega]
  exact Nat.add_right_cancel (e.trans u.symm)

def Column (y : Part R B) : Prop := ∀ j, get y j = if j.val+1 < R then 1 else 0

theorem column_size {y : Part R B} (h : Column y) : size y = R-1 := by
  cases R with
  | zero => simp [size]
  | succ R =>
    rw [size,Fin.sum_univ_castSucc]
    have e (i : Fin R) : get y i.castSucc = 1 := (h _).trans (ite_eq_left (Nat.succ_lt_succ i.isLt))
    simp [e,h (Fin.last _)]

theorem contributes (pos : 0 < R) (hB : ℓ+1 ≤ B) {y : Part R B} (col : Column y)
    (μ : profile R (ℓ+1)) :
    ∃ ν : profile R ℓ, output hB μ ∈ transition (output (Nat.le_of_succ_le hB) ν) y := by
  obtain ⟨ν,h⟩ := corner μ
  refine ⟨ν, (mem_transition ..).mpr ?_⟩
  have ar : size (output (Nat.le_of_succ_le hB) ν) + size y = size (output hB μ) := by
    rw [output_size pos,output_size pos,column_size col,Nat.mul_succ]
  rw [vertical (fun i => by rw [col i]; split <;> omega) ar]
  · exact Nat.zero_lt_one
  · intro i
    change ℓ - ν.val i.rev ≤ ℓ+1 - μ.val i.rev
    have := h i.rev
    omega
  intro i
  change ℓ+1 - μ.val i.rev ≤ ℓ - ν.val i.rev + 1
  have := h i.rev
  omega

end ThreePlane.Compute.LR.Product.Atlas.Suffix
