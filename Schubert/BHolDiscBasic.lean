module

public import Schubert.BHolData
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! # The square of an evaluation determinant

The square is independent of the ordering of the ordinary sheets. This
makes it a genuine scalar on the base. At exceptional values its stored
value is immaterial, since only the punctured germ enters the order.
-/

noncomputable section
namespace Schubert.BHol
open Filter Topology Set
open scoped Classical OnePoint
variable {Y : Type} {d : ℕ}

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

theorem analytic_det {A : ℂ → Mat d}
    (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0) :
    AnalyticAt ℂ (fun t => (A t).det) 0 := by
  simp_rw [Matrix.det_apply']
  refine Finset.analyticAt_fun_sum _ (fun σ _ => analyticAt_const.fun_mul ?_)
  exact Finset.analyticAt_fun_prod _ (fun j _ => ha (σ j) j)

theorem det_of_indep {M : Mat d} (hi : LinearIndependent ℂ M.col) : M.det ≠ 0 := by
  rwa [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit,Matrix.mulVec_injective_iff]

theorem det_of_jets {M : Mat d}
    (h : ∀ v : Fin d → ℂ, (∀ i, ∑ j, v j * M i j = 0) → ∀ j, v j = 0) :
    M.det ≠ 0 := by
  apply det_of_indep
  rw [Fintype.linearIndependent_iff]
  intro v hv
  refine h v (fun i => ?_)
  have e := congrFun hv i
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Matrix.col,Matrix.transpose_apply] using e

theorem det_factor {M : Mat d} {i k : Fin d} (ne : k ≠ i) {s : ℂ} {u : Fin d → ℂ}
    (eq : M i = M k + s • u) : M.det = s * (M.updateRow i u).det := by
  calc
    _ = (M.updateRow i (M i)).det := by rw [Matrix.updateRow_eq_self]
    _ = _ := by rw [eq,Matrix.det_updateRow_add,Matrix.det_updateRow_eq_zero ne,
      zero_add,Matrix.det_updateRow_smul]

def evalMat (f : Fin d → Y → ℂ) (a : Fin d → Y) : Mat d :=
  Matrix.of (fun i j => f j (a i))

theorem square_perm (f : Fin d → Y → ℂ) (a : Fin d → Y) (σ : Equiv.Perm (Fin d)) :
    (evalMat f (a ∘ σ)).det ^ 2 = (evalMat f a).det ^ 2 := by
  change ((evalMat f a).submatrix σ id).det ^ 2 = _
  rw [Matrix.det_permute,mul_pow]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]

namespace Cover
variable [TopologicalSpace Y] (C : Cover Y d)

abbrev Fiber (b : ℂ) := ↥(C.p ⁻¹' {↑b})

def Label (b : ℂ) (a : Fin d → Y) : Prop :=
  Function.Injective a ∧ ∀ j, C.p (a j) = ↑b

def discriminant (f : Fin d → Y → ℂ) (b : ℂ) : ℂ :=
  if h : ∃ a, C.Label b a then (evalMat f h.choose).det ^ 2 else 0

theorem label_equiv {b : ℂ} {a : Fin d → Y} (ha : C.Label b a) :
    ∃ e : Fin d ≃ C.Fiber b, ∀ i, (e i).val = a i := by
  let l : Fin d → C.Fiber b := fun i => ⟨a i,ha.2 i⟩
  have li : Function.Injective l := fun i j h => ha.1 (congrArg Subtype.val h)
  let := (C.fin ↑b).fintype
  have lo := Nat.card_le_card_of_injective l li
  have hi := C.size b
  change Nat.card (C.Fiber b) + _ = d at hi
  rw [Nat.card_fin] at lo
  have e : Function.Bijective l := by
    rw [Fintype.bijective_iff_injective_and_card,Fintype.card_fin,← Nat.card_eq_fintype_card]
    exact ⟨li,by omega⟩
  exact ⟨Equiv.ofBijective _ e,fun _ => rfl⟩

theorem discr_label (f : Fin d → Y → ℂ) {b : ℂ} {a : Fin d → Y} (ha : C.Label b a) :
    C.discriminant f b = (evalMat f a).det ^ 2 := by
  have h : ∃ k, C.Label b k := ⟨a,ha⟩
  rw [discriminant,dite_eq_left h]
  obtain ⟨p,hp⟩ := C.label_equiv h.choose_spec
  obtain ⟨q,hq⟩ := C.label_equiv ha
  let σ := p.trans q.symm
  have eq : h.choose = a ∘ σ := by
    funext i
    rw [Function.comp_apply,← hp,← hq]
    simp [σ]
  rw [eq,square_perm]

theorem tendsto_param (y : Y) : Tendsto (C.s y) (𝓝 0) (𝓝 y) :=
  (C.param y).2.1.le

theorem param_center (y : Y) : C.s y 0 = y := (C.param y).1

theorem eventually_separate [T2Space Y] {a b : ℂ → Y} {x y : Y}
    (ha : Tendsto a (𝓝 0) (𝓝 x)) (hb : Tendsto b (𝓝 0) (𝓝 y)) (h : x ≠ y) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), a t ≠ b t := by
  obtain ⟨U,V,ou,ov,hx,hy,dis⟩ := t2_separation h
  filter_upwards [ha.mono_left nhdsWithin_le_nhds (ou.mem_nhds hx),
    hb.mono_left nhdsWithin_le_nhds (ov.mem_nhds hy)] with t hu hv he
  exact disjoint_left.mp dis hu (he.symm ▸ hv)

theorem simple_labels [T2Space Y] {a : Fin d → Y} (ha : Function.Injective a)
    {p : ℂ → ℂ} (h : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ i, C.p (C.s (a i) t) = ↑(p t)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), C.Label (p t) (fun i => C.s (a i) t) := by
  have aux : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ i j, C.s (a i) t = C.s (a j) t → i = j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : i = j
    · exact Eventually.of_forall fun _ _ => e
    exact (eventually_separate (C.tendsto_param (a i)) (C.tendsto_param (a j)) (ha.ne e)).mono
      (fun _ hn he => (hn he).elim)
  exact (aux.and h).mono fun _ h => ⟨fun i j => h.1 i j,h.2⟩

end Cover
end Schubert.BHol
