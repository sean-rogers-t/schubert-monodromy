module

public import ThreeCover.Front
public import ThreeCover.Differential

/-!
# Explicit conormal from a reduced equation of the framed divisor

The entry index is (flag, column, row). For column frames g and ordinary
entry partials, the trace tuple is Aᵢ = gᵢ (gradᵢ P)ᵀ. We express this as a
sum of rank-one endomorphisms. No variable of the solution plane is used.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Frame

open Cover Module MvPolynomial

variable {K L ι b : Type*} [Field K] [Field L] [Algebra K L]
variable [Fintype ι] [Fintype b]

/-- Pull a row vector of entry derivatives back along Y ↦ (Yᵢgᵢ)ᵢ. -/
def entryForm (g : ι → Frame L b) (v : ι × b × b → L) :
    Dual L (ι → End L (b → L)) :=
  (∑ t, v t • (LinearMap.proj t : (ι × b × b → L) →ₗ[L] L)).comp (flagEval g)

/-- The matrix of trace representatives, in outer-product notation. -/
def entryTuple (g : ι → Frame L b) (v : ι × b × b → L) (i : ι) : End L (b → L) :=
  ∑ j, ∑ l, v (i,j,l) • (LinearMap.proj l : (b → L) →ₗ[L] L).smulRight (g i j)

theorem entryForm_apply (g : ι → Frame L b) (v : ι × b × b → L)
    (Y : ι → End L (b → L)) :
    entryForm g v Y = ∑ t, v t * flagEval g Y t := by
  simp [entryForm]

theorem entry_represents (g : ι → Frame L b) (v : ι × b × b → L) :
    Represents (entryForm g v) (entryTuple g v) := by
  intro Y
  rw [entryForm_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type, ← tracePair_apply]
  simp only [entryTuple, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    tracePair_smulRight, smul_eq_mul]
  rfl

omit [Fintype ι] [Fintype b] in
theorem eval_surjective (g : ι → Frame L b) : Function.Surjective (flagEval g) := by
  intro y
  refine ⟨fun i => (g i).constr L (fun j l => y (i,j,l)), ?_⟩
  funext ⟨i,j,l⟩
  change ((g i).constr L (fun j l => y (i,j,l)) (g i j)) l = _
  rw [Basis.constr_basis]

theorem entryForm_nonzero (g : ι → Frame L b) {v : ι × b × b → L}
    (h : ∃ t, v t ≠ 0) : entryForm g v ≠ 0 := by
  classical
  obtain ⟨t,ht⟩ := h
  obtain ⟨Y,hY⟩ := eval_surjective g (Pi.single t 1)
  intro he
  have e := entryForm_apply g v Y
  rw [he,hY, Finset.sum_eq_single t] at e
  · exact ht (by simpa using e.symm)
  · exact fun u _ hu => by simp [Pi.single_eq_of_ne hu]
  · simp

/-- Ordinary entrywise partial derivatives, evaluated at the tuple. -/
def partials (g : ι → Frame L b) (P : MvPolynomial (ι × b × b) K) (t : ι × b × b) :=
  aeval (flagEntries g) (pderiv t P)

theorem entryForm_chain {g : ι → Frame L b} {P : MvPolynomial (ι × b × b) K}
    (h : aeval (flagEntries g) P = 0) :
    (flagVelocity K g).range ≤ (entryForm g (partials g P)).ker := by
  rintro Y ⟨δ,rfl⟩
  rw [LinearMap.mem_ker, entryForm_apply, ← LinearMap.comp_apply, coordinates]
  exact (chain_for_entries (flagEntries g) δ P).symm.trans (by rw [h, map_zero])

variable [CharZero K] {n k m : ℕ}
  {a : ι → Fin k → ℕ} {g : ι → Frame L (Fin n)}
  {P : MvPolynomial (ι × Fin n × Fin n) K}

theorem equation_normal (p : Shape a n m)
    (hgen : entryIdeal K (flagEntries g) = Ideal.span {P}) (hne : P ≠ 0)
    {H : Submodule L (Fin n → L)} (h : Solution g a m H) (c : Critical H (steps g a m)) :
    Normal H (steps g a m) (entryForm g (partials g P)) := by
  have d := divisorial_of_ker_eq_span_singleton hgen
  have hp : P ∈ entryIdeal K (flagEntries g) := by rw [hgen, Ideal.mem_span_singleton]
  obtain ⟨ω,hω⟩ := c.normal (expected p d h)
  refine ⟨entryForm_nonzero g (generator_regular hgen hne), fun X Y hy => ?_⟩
  apply entryForm_chain (P := P) hp
  rw [normal_kernel p d h hω]
  exact hω.2 X Y hy

/-- Read the actual branch conormal from the reduced relation. In
particular the recovered subspace has dimension at least two in every rank,
independently of the number of critical solutions or the fiber dimension. -/
theorem equation_conormal {E : Type*} [Field E] [Algebra K E]
    {g₀ : ι → Frame E (Fin n)} (p : Shape a n m)
    (hi : AlgebraicIndependent K (flagEntries g₀))
    (h₀ : ∃ H, Solution g₀ a m H)
    (hgen : entryIdeal K (flagEntries g) = Ideal.span {P}) (hne : P ≠ 0)
    {H : Submodule L (Fin n → L)} (h : Solution g a m H) (c : Critical H (steps g a m)) :
    let ω := entryForm g (partials g P)
    let A := entryTuple g (partials g P)
    (flagVelocity K g).range = LinearMap.ker ω ∧ Represents ω A ∧
    ∑ i, A i = 0 ∧ 2 ≤ finrank L (shared A) ∧
    ∀ Q, Solution g a m Q → Critical Q (steps g a m) →
      Normal Q (steps g a m) ω ∧ shared A ≤ Q ∧
      ∀ i, A i ∈ rowSpan (fun j => Q ⊓ steps g a m i j)
        (fun j => (Q ⊔ steps g a m i j).dualAnnihilator) := by
  have w := positive_of_independent hi h₀
  have d := divisorial_of_ker_eq_span_singleton hgen
  have hn := equation_normal p hgen hne h c
  have hr := entry_represents g (partials g P)
  refine ⟨normal_kernel p d h hn, hr, (hr.rows hn).1,
    generic_conormal_dimension p w d h hn hr, fun Q hQ cQ => ?_⟩
  have hN := common_normal p d h hn hQ cQ
  exact ⟨hN, hr.shared_le hN, (hr.rows hN).2⟩

end ThreePlane.Frame
