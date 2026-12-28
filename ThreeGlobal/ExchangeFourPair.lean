module

public import ThreeGlobal.ExchangeFourStrip

/-! Two residual rows whose lengths exceed the width together. -/

@[expose] public section
namespace ThreePlane.Compute.Four

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Duality ThreePlane.Compute.Pieri
open ThreePlane.Exchange.Simplify.Common

variable {ι : Type} [Fintype ι] {m n : ℕ} {a : ι → Fin 2 → ℕ}

theorem pairCut (K : Type) [Field K] [CharZero K] (s : Shape a (2+(m+1)) (m+1))
    (flat : ∀ i, a i 1 = 0) (strict : ∀ i, weight a i < width (m+1) a)
    {u v : ι} (ne : u ≠ v) (heavy : m+1 < weight a u + weight a v) :
    ∃ b : ι → Fin 2 → ℕ, Shape b (2+m) m ∧
      genericDegree K (2+(m+1)) (m+1) a = genericDegree K (2+m) m b ∧
      (∀ i, b i 1 = 0) ∧ active b = active a ∧
      weight b u + 1 = weight a u ∧ weight b v + 1 = weight a v ∧
      ∀ i, i ≠ u → i ≠ v → weight b i = weight a i := by
  classical
  have w : width (m+1) a = m+1 := by simp [width,flat]
  have weight_eq (i : ι) : weight a i = a i 0 := by simp [weight,flat]
  have lim (i : ι) : a i 0 ≤ m := by
    have h := strict i
    rw [w,weight_eq] at h
    exact Nat.le_of_lt_succ h
  rw [weight_eq,weight_eq] at heavy
  have lu := lim u
  have lv := lim v
  let r (i : ι) : Fin (m+1) :=
    if i = u then ⟨a u 0 - 1,by omega⟩
    else if i = v then ⟨m+1-a u 0,by omega⟩ else Fin.last m
  have ru : (r u).val = a u 0 - 1 := by simp [r]
  have rv : (r v).val = m+1-a u 0 := by simp [r,ne.symm]

  have other (i : ι) (hi : i ≠ u) (hj : i ≠ v) : (r i).val = m := by
    simp [r,hi,hj]
  have cost (i : ι) : (m - (r i).val) =
      (if i = u then m+1-a u 0 else 0) + (if i = v then a u 0-1 else 0) := by
    by_cases hi : i = u
    · subst i; simp [ru,ne]; omega
    by_cases hj : i = v
    · subst i; simp [rv,ne.symm]; omega
    simp [other i hi hj,hi,hj]
  have hit (i : ι) : (r i).val < a i 0 ↔ i = u ∨ i = v := by
    by_cases hi : i = u
    · subst i; rw [ru]; exact iff_of_true (by omega) (.inl rfl)
    by_cases hj : i = v
    · subst i; rw [rv]; exact iff_of_true (by omega) (.inr rfl)
    rw [other i hi hj]
    exact iff_of_false (not_lt_of_ge (lim i)) (not_or.mpr ⟨hi,hj⟩)
  have value (i : ι) : transpose (m+1) (a i) (r i) =
      (if i = u then 1 else 0) + (if i = v then 1 else 0) := by
    rw [height]
    by_cases hi : i = u
    · subst i; simp [hit,flat,ne]
    simp [hit,flat,hi]
  have hr : legal a r := by
    constructor
    · simp only [cost,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      omega
    simp [value,Finset.sum_add_distrib]
  obtain ⟨sh,e⟩ := cut_degree K s hr
  have bot (i : ι) : cut a r i 1 = 0 := by simpa [flat] using cut_entry s r i 1
  have delta (i : ι) :
      weight (cut a r) i + (if i = u ∨ i = v then 1 else 0) = weight a i := by
    simpa only [weight,flat,bot,Nat.sub_zero,hit] using cut_entry s r i 0

  have downU : weight (cut a r) u + 1 = weight a u := by simpa using delta u
  have downV : weight (cut a r) v + 1 = weight a v := by simpa using delta v
  have same (i : ι) (hi : i ≠ u) (hj : i ≠ v) : weight (cut a r) i = weight a i := by
    simpa [hi,hj] using delta i
  refine ⟨_,sh,e,bot,?_,downU,downV,same⟩
  ext i
  rw [mem_active,mem_active]
  rw [weight_eq] at downU downV
  by_cases hi : i = u
  · subst i; rw [weight_eq]; omega
  by_cases hj : i = v
  · subst i; rw [weight_eq]; omega
  rw [same i hi hj]

end ThreePlane.Compute.Four
