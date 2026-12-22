module

public import Schubert.BHolData
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Sections of minimum total height

Choose one section for each sheet, requiring only that their leading
vectors at infinity be independent. A smallest possible sum of heights
makes these vectors adapted to every degree. Replacing a single vector
proves that the expansion of a section of height n can use only vectors
of height at most n.
-/

noncomputable section
namespace Schubert.BHol.Cover
open Finset Module LinearMap

variable {Y : Type} [TopologicalSpace Y] {d : ℕ} (C : Cover Y d)

/-- A tuple with independent leading terms and least possible total height. -/
structure Least (r : Fin d → ℕ) (f : Fin d → Y → ℂ) : Prop where
  mem : ∀ i, f i ∈ C.sec (r i)
  indep : LinearIndependent ℂ (fun i => C.lead (f i))
  min : ∀ (t : Fin d → ℕ) (g : Fin d → Y → ℂ), (∀ i, g i ∈ C.sec (t i)) →
    LinearIndependent ℂ (fun i => C.lead (g i)) → ∑ i, r i ≤ ∑ i, t i

theorem least_exists (ha : C.Ample) :
    ∃ (r : Fin d → ℕ) (f : Fin d → Y → ℂ), C.Least r f := by
  classical
  let good (N : ℕ) := ∃ (r : Fin d → ℕ) (f : Fin d → Y → ℂ),
    (∑ i, r i) = N ∧ (∀ i, f i ∈ C.sec (r i)) ∧ LinearIndependent ℂ (fun i => C.lead (f i))
  have ex : ∃ N, good N := by
    obtain ⟨m,hm⟩ := ha
    let b := Pi.basisFun ℂ (Fin d)
    choose f hf ef using fun i => hm (b i)
    refine ⟨_,fun _ => m,f,rfl,hf,?_⟩
    simp_rw [ef]
    exact b.linearIndependent
  obtain ⟨r,f,eq,mem,ind⟩ := Nat.find_spec ex
  refine ⟨r,f,mem,ind,fun t g ht hg => ?_⟩
  rw [eq]
  exact Nat.find_min' ex ⟨t,g,rfl,ht,hg⟩

/-- Evaluation of the leading terms on the space of height n. -/
def leadMap (n : ℕ) : C.sec n →ₗ[ℂ] (Fin d → ℂ) :=
  C.lead.comp (C.sec n).subtype

variable {C} {r : Fin d → ℕ} {f : Fin d → Y → ℂ}

namespace Least

/-- A nonzero coefficient permits a basis exchange at the specified index. -/
theorem bound (h : C.Least r f) {m : ℕ} {x : Y → ℂ} (hx : x ∈ C.sec m)
    (v : Fin d → ℂ) (eq : C.lead x = ∑ j, v j • C.lead (f j))
    (i : Fin d) (hi : v i ≠ 0) : r i ≤ m := by
  by_contra! lt
  let t := Function.update r i m
  let g := Function.update f i x
  have hg (j) : g j ∈ C.sec (t j) := by
    by_cases hj : j = i
    · subst j
      simpa [t,g] using hx
    simpa [t,g,hj] using h.mem j
  have ind : LinearIndependent ℂ (fun j => C.lead (g j)) := by
    change LinearIndependent ℂ (C.lead ∘ Function.update f i x)
    rw [Function.comp_update]
    refine h.indep.update i _ ⟨1,one_mem _,Finsupp.equivFunOnFinite.symm v,?_,?_⟩
    · exact mem_nonZeroDivisors_iff_ne_zero.mpr hi
    rw [one_smul,Finsupp.linearCombination_apply,Finsupp.sum_fintype _ _ (by simp)]
    exact eq
  apply (h.min t g hg ind).not_gt
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ _,?_⟩
  · by_cases hj : j = i
    · subst j
      simpa [t] using lt.le
    simp [t,hj]
  simpa [t] using lt

theorem expansion (h : C.Least r f) (x : Fin d → ℂ) :
    ∃ v : Fin d → ℂ, x = ∑ j, v j • C.lead (f j) := by
  let b := fun j => C.lead (f j)
  let B := basisOfLinearIndependentOfCardEqFinrank' b h.indep (finrank_pi ℂ).symm
  refine ⟨B.equivFun x,?_⟩
  have eq := B.sum_equivFun x
  dsimp only [B] at eq
  rw [coe_basisOfLinearIndependentOfCardEqFinrank'] at eq
  exact eq.symm

/-- Under inclusion of the leading-term images, minimality identifies
each such image with the span of the vectors up to that height. -/
theorem lead_range (h : C.Least r f) (n : ℕ)
    (lift : ∀ i, r i ≤ n → C.lead (f i) ∈ range (C.leadMap n)) :
    range (C.leadMap n) =
      Submodule.span ℂ (Set.range (fun i : {j // r j ≤ n} => C.lead (f i.val))) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    obtain ⟨v,e⟩ := h.expansion (C.lead x.val)
    change C.lead x.val ∈ _
    rw [e]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : v i = 0
    · rw [hi,zero_smul]
      exact Submodule.zero_mem _
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨i,h.bound x.property v e i hi⟩,rfl⟩)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact lift i.val i.property

theorem lead_rank (h : C.Least r f) (n : ℕ)
    (lift : ∀ i, r i ≤ n → C.lead (f i) ∈ range (C.leadMap n)) :
    finrank ℂ (range (C.leadMap n)) = ∑ i, if r i ≤ n then 1 else 0 := by
  have ind : LinearIndependent ℂ (fun i : {j // r j ≤ n} => C.lead (f i.val)) :=
    h.indep.comp (fun j : {i // r i ≤ n} => j.val) Subtype.val_injective
  rw [h.lead_range n lift,finrank_span_eq_card ind,Fintype.card_subtype,Finset.sum_boole,
    Nat.cast_id]

end Least
end Schubert.BHol.Cover
