module

public import ThreeGlobal.RealizeTranslation

/-!
# Polynomial separation for different systems of intervals

Use at most d−1 columns of each flag matrix. A common factor is invariant
under the shears from both systems. At a separated interval the second
system gives arbitrary column translations in one direction outside the
first upper space. The first system carries these to all directions.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open Module Submodule MvPolynomial

variable {K ι κ : Type} [Field K] [DecidableEq ι] {d : ℕ}
  {P Q H : MvPolynomial (Entry ι κ d) K}
  {A S A' S' : ι → Submodule K (Vector K d)}

/-- These two families are the shears fixing S pointwise and those
inducing the identity modulo A. -/
def IntervalInvariant (A S : ι → Submodule K (Vector K d))
    (P : MvPolynomial (Entry ι κ d) K) : Prop :=
  ∀ (i : ι) (v : Vector K d) (φ : Vector K d →ₗ[K] K),
    φ v = 0 → (S i ≤ φ.ker ∨ v ∈ A i) → LineInvariant P (shear κ i v φ)

theorem shear_nil (i : ι) (v : Vector K d) (φ : Vector K d →ₗ[K] K) (zero : φ v = 0)
    (x : Values K ι κ d) : shear κ i v φ (shear κ i v φ x) = 0 := by
  apply values_ext
  intro k l
  rw [col_shear,col_shear,ite_eq_left rfl,map_smul,zero,smul_zero,zero_smul,ite_self]
  rfl

variable [Infinite K]

theorem IntervalInvariant.factor (fix : IntervalInvariant A S P) (nz : P ≠ 0) (div : H ∣ P) :
    IntervalInvariant A S H :=
  fun i v φ zero allow => (fix i v φ zero allow).factor nz div

variable [Fintype κ] [DecidableEq κ]

theorem IntervalInvariant.column (left : IntervalInvariant A S P)
    (right : IntervalInvariant A' S' P) (small : Fintype.card κ < d)
    {i : ι} (apart : ¬ A' i ≤ S i) (j : κ) (u : Vector K d) :
    Translation P (bump i j u) := by
  obtain ⟨v,ha,hs⟩ := Set.not_subset.mp (show ¬(A' i : Set (Vector K d)) ⊆ S i from apart)
  obtain ⟨φ,ne,kill⟩ := Submodule.exists_le_ker_of_notMem hs
  have move : Translation P (bump i j v) := translation_of_shear small
    (fun ψ h => right i v ψ h (.inr ha)) j
  let t := φ u / φ v
  let w := u - t • v
  have zero : φ w = 0 := by
    rw [show w = _ from rfl,map_sub,map_smul,smul_eq_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ ne).symm
  have other := move.transport (left i w φ zero (.inl kill)) (shear_nil i w φ zero)
  rw [shear_bump] at other
  have rest : Translation P (bump i j w) := by
    simpa only [inv_smul_smul₀ ne] using other.smul (φ v)⁻¹
  have sum := rest.add (move.smul t)
  rw [← map_smul,← map_add,show w+t • v = u from sub_add_cancel _ _] at sum
  exact sum

theorem constant_of_translations [Fintype ι]
    (translations : ∀ (i : ι) (j : κ) (v : Vector K d), Translation P (bump i j v)) :
    P = C (eval 0 P) := by
  have aux (s : Finset (ι × κ)) (x : Values K ι κ d)
      (off : ∀ i j, (i,j) ∉ s → col x i j = 0) : eval x P = eval 0 P := by
    induction s using Finset.induction_on generalizing x with
    | empty =>
      have eq : x = 0 := values_ext (fun i j => off _ _ (Finset.notMem_empty _))
      rw [eq]
    | @insert a s _ ih =>
      obtain ⟨i,j⟩ := a
      let y := x + (-1 : K) • bump i j (col x i j)
      have hy (k : ι) (l : κ) (h : (k,l) ∉ s) : col y k l = 0 := by
        unfold y
        rw [col_add,col_smul,col_bump]
        by_cases eq : k = i ∧ l = j
        · obtain ⟨rfl,rfl⟩ := eq
          simp
        rw [ite_eq_right eq,smul_zero,add_zero]
        exact off _ _ (by simp only [Finset.mem_insert,Prod.mk.injEq]; exact not_or.mpr ⟨eq,h⟩)
      exact (translations i j _ x (-1)).symm.trans (ih y hy)
  exact MvPolynomial.funext fun x => (aux Finset.univ x
    (fun _ _ h => (h (Finset.mem_univ _)).elim)).trans (eval_C _).symm

/-- Coprimality is proved on the ambient polynomial ring, including
the complement of every flag projection chart. -/
theorem interval_separation [Fintype ι] (small : Fintype.card κ < d)
    (left : IntervalInvariant A S P) (right : IntervalInvariant A' S' Q)
    (apart : ∀ i, ¬ A' i ≤ S i) (p : P ≠ 0) (q : Q ≠ 0) : IsRelPrime P Q := by
  intro H hp hq
  have eq : H = C (eval 0 H) := constant_of_translations fun i =>
    (left.factor p hp).column (right.factor q hq) small (apart i)
  have nz : eval 0 H ≠ 0 := by
    intro z
    rw [z,map_zero] at eq
    exact p (zero_dvd_iff.mp (eq ▸ hp))
  exact eq.symm ▸ (isUnit_iff_ne_zero.mpr nz).map C

end ThreePlane.Exchange.Realize
