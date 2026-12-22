module

public import Schubert.BHolSeparateLocal

@[expose] public section

/-!
# Pairwise separation supplies all leading coefficients

If degree n suffices to distinguish any ordered pair over infinity,
degree (d−1)n suffices to prescribe all d leading values. For d = 1
the empty product already provides the constant one.
-/

noncomputable section
namespace Schubert.BHol.Cover
open Filter Topology
open scoped Classical OnePoint

variable {Y : Type} [TopologicalSpace Y] {d n m : ℕ} (C : Cover Y d)

theorem sec_one : (1 : Y → ℂ) ∈ C.sec 0 := by
  constructor
  · intro y _
    exact analyticAt_const
  intro y _
  simp only [Pi.one_apply,pow_zero,mul_one,ite_self]
  exact analyticAt_const

theorem sec_mul {f g : Y → ℂ} (hf : f ∈ C.sec n) (hg : g ∈ C.sec m) :
    f * g ∈ C.sec (n+m) := by
  constructor
  · exact fun y hy => (hf.1 y hy).fun_mul (hg.1 y hy)
  intro y hy
  apply ((hf.2 y hy).fun_mul (hg.2 y hy)).congr
  filter_upwards with t
  simp only [Pi.mul_apply,pow_add]
  split <;> ring

theorem sec_product {ι : Type*} (T : Finset ι) (f : ι → Y → ℂ)
    (hf : ∀ j ∈ T, f j ∈ C.sec n) : (∏ j ∈ T, f j) ∈ C.sec (T.card * n) := by
  induction T using Finset.induction_on with
  | empty => simpa using C.sec_one
  | @insert j T hj ih =>
    rw [Finset.prod_insert hj,Finset.card_insert_of_notMem hj,add_mul,one_mul,add_comm]
    exact C.sec_mul (hf j (Finset.mem_insert_self _ _))
      (ih fun l hl => hf l (Finset.mem_insert_of_mem hl))

theorem leading_delta (i : Fin d)
    (sep : ∀ j : Fin d, i ≠ j → ∃ f ∈ C.sec n, f (C.inf i) = 1 ∧ f (C.inf j) = 0) :
    ∃ g ∈ C.sec ((d-1)*n), g (C.inf i) = 1 ∧ ∀ j, i ≠ j → g (C.inf j) = 0 := by
  let T := Finset.univ.erase i
  have each (j : Fin d) : ∃ f ∈ C.sec n, j ∈ T → f (C.inf i) = 1 ∧ f (C.inf j) = 0 := by
    by_cases h : j ∈ T
    · obtain ⟨f,hf,e⟩ := sep j (Finset.mem_erase.mp h).1.symm
      exact ⟨f,hf,fun _ => e⟩
    exact ⟨0,(C.sec n).zero_mem,fun h' => (h h').elim⟩
  choose f hf pair using each
  have card : T.card = d-1 := by simp [T]
  refine ⟨∏ j ∈ T, f j,card ▸ C.sec_product T f (fun j _ => hf j),?_,?_⟩
  · rw [Finset.prod_apply]
    exact Finset.prod_eq_one fun j hj => (pair j hj).1
  intro j ne
  rw [Finset.prod_apply]
  have mem : j ∈ T := Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ j⟩
  exact Finset.prod_eq_zero mem (pair j mem).2

theorem prescribe (n : ℕ)
    (sep : ∀ i j : Fin d, i ≠ j → ∃ f ∈ C.sec n, f (C.inf i) = 1 ∧ f (C.inf j) = 0)
    (v : Fin d → ℂ) : ∃ f ∈ C.sec ((d-1)*n), C.lead f = v := by
  choose g hg same off using fun i => C.leading_delta i (sep i)
  refine ⟨∑ i, v i • g i,(C.sec _).sum_mem fun i _ => (C.sec _).smul_mem _ (hg i),?_⟩
  funext j
  change (∑ i, v i • g i) (C.inf j) = v j
  rw [Finset.sum_apply,Fintype.sum_eq_single j]
  · rw [Pi.smul_apply,same,smul_eq_mul,mul_one]
  intro i ne
  rw [Pi.smul_apply,off i j ne,smul_zero]

theorem ample (S : Set Y) (fin : S.Finite) (miss : ∀ y ∈ S, C.p y ≠ ∞)
    (sep : ∀ i j : Fin d, i ≠ j → ∃ f : Y → ℂ, f (C.inf i) = 1 ∧ f (C.inf j) = 0 ∧
      (∀ y ∉ S, AnalyticAt ℂ (f ∘ C.s y) 0) ∧
      (∀ y ∈ S, ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧
        ∀ᶠ t in 𝓝[≠] (0:ℂ), f (C.s y t) = u t / t)) :
    C.Ample := by
  refine ⟨(d-1) * S.ncard,C.prescribe S.ncard ?_⟩
  intro i j ne
  obtain ⟨f,hi,hj,reg,pole⟩ := sep i j ne
  obtain ⟨g,hg,agr⟩ := C.clear_poles S fin miss f reg pole
  exact ⟨g,hg,(agr _ (C.inf i).property).trans hi,(agr _ (C.inf j).property).trans hj⟩

end Schubert.BHol.Cover

