module

public import ThreeCover.Gradient

/-!
# A polynomial test on a reduced divisorial equation

Some 2-by-2 minor of the concatenation of the trace blocks is nonzero
modulo the equation. The two columns are allowed to come from different
blocks. We do not assert that a single block must have rank at least two.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Frame

open Cover Module MvPolynomial

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}

def col (A : ι → End L (Fin n → L)) (t : ι × Fin n) :=
  A t.1 (Pi.basisFun L (Fin n) t.2)

theorem shared_le_of_col {A : ι → End L (Fin n → L)}
    {W : Submodule L (Fin n → L)} (h : ∀ t, col A t ∈ W) : shared A ≤ W := by
  apply iSup_le
  intro i
  rw [LinearMap.range_eq_map, ← (Pi.basisFun L (Fin n)).span_eq, Submodule.map_span_le]
  rintro _ ⟨j,rfl⟩
  exact h (i,j)

theorem two_by_two {A : ι → End L (Fin n → L)} (hd : 2 ≤ finrank L (shared A)) :
    ∃ t u r s, col A t r * col A u s - col A t s * col A u r ≠ 0 := by
  classical
  have hn : ∃ t r, col A t r ≠ 0 := by
    by_contra! hz
    have he : shared A = ⊥ := bot_unique (shared_le_of_col fun t =>
      (Submodule.mem_bot _).mpr (funext (hz t)))
    rw [he, finrank_bot] at hd
    omega
  obtain ⟨t,r,ht⟩ := hn
  have hn' : col A t ≠ 0 := fun he => ht (congrFun he r)
  by_contra! hz
  have hl : shared A ≤ Submodule.span L {col A t} := by
    apply shared_le_of_col
    intro u
    refine Submodule.mem_span_singleton.mpr ⟨col A u r / col A t r, ?_⟩
    funext s
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff ht]
    exact (mul_comm _ _).trans ((sub_eq_zero.mp (hz t u r s)).symm.trans (mul_comm _ _))
  have hb := hd.trans (Submodule.finrank_mono hl)
  rw [finrank_span_singleton hn'] at hb
  omega

def blockEntry (P : MvPolynomial (ι × Fin n × Fin n) K) (r : Fin n) (t : ι × Fin n) :=
  ∑ j, (pderiv (t.1,j,t.2) P) * X (t.1,j,r)

def blockMinor (P : MvPolynomial (ι × Fin n × Fin n) K) (r s : Fin n) (t u : ι × Fin n) :=
  blockEntry P r t * blockEntry P s u - blockEntry P s t * blockEntry P r u

theorem blockEntry_eval (g : ι → Frame L (Fin n)) (P : MvPolynomial (ι × Fin n × Fin n) K)
    (r : Fin n) (t : ι × Fin n) :
    aeval (flagEntries g) (blockEntry P r t) = col (entryTuple g (partials g P)) t r := by
  simp only [blockEntry, map_sum, map_mul, aeval_X, col, entryTuple, Pi.basisFun_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single t.2]
  · simp [flagEntries, partials]
  · intro l _ hl
    simp [Pi.single_eq_of_ne hl]
  · simp

variable [CharZero K] [Fintype ι] {k m : ℕ}
  {a : ι → Fin k → ℕ} {g : ι → Frame L (Fin n)}
  {P : MvPolynomial (ι × Fin n × Fin n) K}

theorem minor_not_dvd {E : Type*} [Field E] [Algebra K E]
    {g₀ : ι → Frame E (Fin n)} (p : Shape a n m)
    (hi : AlgebraicIndependent K (flagEntries g₀))
    (h₀ : ∃ H, Solution g₀ a m H)
    (hgen : entryIdeal K (flagEntries g) = Ideal.span {P}) (hne : P ≠ 0)
    {H : Submodule L (Fin n → L)} (h : Solution g a m H) (c : Critical H (steps g a m)) :
    ∃ r s t u, ¬ P ∣ blockMinor P r s t u := by
  obtain ⟨_,_,_,hr,_⟩ := equation_conormal p hi h₀ hgen hne h c
  obtain ⟨t,u,r,s,hu⟩ := two_by_two hr
  refine ⟨r,s,t,u,fun he => hu ?_⟩
  have hm : blockMinor P r s t u ∈ entryIdeal K (flagEntries g) := by
    rw [hgen, Ideal.mem_span_singleton]
    exact he
  change aeval (flagEntries g) (blockMinor P r s t u) = 0 at hm
  simpa only [blockMinor, map_sub, map_mul, blockEntry_eval] using hm

end ThreePlane.Frame
