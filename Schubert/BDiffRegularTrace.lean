module

public import Schubert.BDiffRegular

@[expose] public section

/-!
# Inversion of the trace on ordinary fibers

The pairing with all sections of a least basis is nondegenerate on every
ordinary fiber. The inverse is unique once its values on the remaining
fibers are set to zero. These values play no role in the punctured germs.
-/

noncomputable section
namespace Schubert.BHol.Cover
open scoped Classical OnePoint Matrix

variable {Y : Type} [TopologicalSpace Y] {d : ℕ} (C : Cover Y d)
    {f : Fin d → Y → ℂ} {F G : Y → ℂ} {B B' : Fin d → ℂ → ℂ}

theorem label_regular {b : ℂ} {a : Fin d → Y} (ha : C.Label b a) : b ∉ C.D := by
  obtain ⟨e,_⟩ := C.label_equiv ha
  have hc := Nat.card_congr e
  rw [Nat.card_fin] at hc
  have h := C.size b
  change Nat.card (C.Fiber b) + _ = d at h
  intro hb
  rw [ite_eq_left hb,← hc] at h
  omega

theorem has_label {b : ℂ} (hb : b ∉ C.D) : ∃ a, C.Label b a := by
  obtain ⟨e⟩ := C.regular_equiv hb
  exact ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,fun i => (e i).property⟩

private theorem sum_label {b : ℂ} {a a' : Fin d → Y} (ha : C.Label b a)
    (ha' : C.Label b a') (w : Y → ℂ) : (∑ i, w (a i)) = ∑ i, w (a' i) := by
  obtain ⟨p,hp⟩ := C.label_equiv ha
  obtain ⟨q,hq⟩ := C.label_equiv ha'
  let := (C.fin ↑b).fintype
  simp_rw [← hp,← hq]
  exact (p.sum_comp fun y => w y.val).trans (q.sum_comp fun y => w y.val).symm

theorem values_exist (f : Fin d → Y → ℂ) (F : Y → ℂ) : ∃ B, C.Trace f F B := by
  refine ⟨fun j b => if h : ∃ a, C.Label b a then
    ∑ k, f j (h.choose k) * F (h.choose k) else 0,?_⟩
  intro b a ha j
  have h : ∃ a, C.Label b a := ⟨a,ha⟩
  simp only [dite_eq_left h]
  exact C.sum_label h.choose_spec ha (fun y => f j y * F y)

private theorem trace_unit (hj : C.JetIndependent f) {b : ℂ} (hb : b ∉ C.D)
    (e : Fin d ≃ C.Fiber b) : IsUnit (evalMat f (fun i => (e i).val))ᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_transpose,isUnit_iff_ne_zero]
  exact C.regular_det hj hb e

private theorem trace_at (hj : C.JetIndependent f) (B : Fin d → ℂ → ℂ)
    (b : ℂ) (hb : b ∉ C.D) :
    ∃ g : Y → ℂ, ∀ a, C.Label b a → ∀ j, B j b = ∑ k, f j (a k) * g (a k) := by
  obtain ⟨e⟩ := C.regular_equiv hb
  let a := fun i => (e i).val
  have ha : C.Label b a := ⟨Subtype.val_injective.comp e.injective,fun i => (e i).property⟩
  obtain ⟨v,hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr (C.trace_unit hj hb e)
    (fun j => B j b)
  let g (y : Y) := if h : C.p y = ↑b then v (e.symm ⟨y,h⟩) else 0
  have eg (i) : g (a i) = v i := by
    rw [show g (a i) = v (e.symm (e i)) from dite_eq_left (ha.2 i),Equiv.symm_apply_apply]
  refine ⟨g,fun a' ha' j => ?_⟩
  refine Eq.trans ?_ (C.sum_label ha ha' (fun y => f j y * g y))
  simp_rw [eg]
  exact (congrFun hv j).symm

theorem trace_exists (hj : C.JetIndependent f) (B : Fin d → ℂ → ℂ) :
    ∃ F : Y → ℂ, (∀ y, C.p y = ∞ → F y = 0) ∧
      (∀ b ∈ C.D, ∀ y, C.p y = ↑b → F y = 0) ∧ C.Trace f F B := by
  choose g hg using C.trace_at hj B
  let G (b : ℂ) (y : Y) := if hb : b ∈ C.D then 0 else g b hb y
  let F (y : Y) := OnePoint.rec (C := fun _ => ℂ) 0 (fun b => G b y) (C.p y)
  have eq (b : ℂ) (y) (hy : C.p y = ↑b) : F y = G b y := by
    unfold F
    rw [hy]
    rfl
  refine ⟨F,?_,?_,?_⟩
  · intro y hy
    unfold F
    rw [hy]
    rfl
  · intro b hb y hy
    rw [eq b y hy]
    exact dite_eq_left hb
  intro b a ha j
  have hb := C.label_regular ha
  rw [hg b hb a ha j]
  apply Finset.sum_congr rfl
  intro i _
  rw [eq b _ (ha.2 i),show G b (a i) = g b hb (a i) from dite_eq_right hb]

theorem trace_unique (hj : C.JetIndependent f)
    (hF : (∀ y, C.p y = ∞ → F y = 0) ∧
      (∀ b ∈ C.D, ∀ y, C.p y = ↑b → F y = 0) ∧ C.Trace f F B)
    (hG : (∀ y, C.p y = ∞ → G y = 0) ∧
      (∀ b ∈ C.D, ∀ y, C.p y = ↑b → G y = 0) ∧ C.Trace f G B) : F = G := by
  funext y
  cases hy : C.p y with
  | infty => exact (hF.1 _ hy).trans (hG.1 _ hy).symm
  | coe b =>
    by_cases hb : b ∈ C.D
    · exact (hF.2.1 b hb _ hy).trans (hG.2.1 b hb _ hy).symm
    obtain ⟨e⟩ := C.regular_equiv hb
    let a := fun i => (e i).val
    have ha : C.Label b a := ⟨Subtype.val_injective.comp e.injective,fun i => (e i).property⟩
    have eq : (fun i => F (a i)) = (fun i => G (a i)) := by
      apply Matrix.mulVec_injective_iff_isUnit.mpr (C.trace_unit hj hb e)
      exact funext fun j => (hF.2.2 b a ha j).symm.trans (hG.2.2 b a ha j)
    obtain ⟨i,hi⟩ := e.surjective ⟨y,hy⟩
    simpa only [a,hi] using congrFun eq i

variable {C}

theorem Trace.add (h : C.Trace f F B) (h' : C.Trace f G B') :
    C.Trace f (F + G) (B + B') := by
  intro b a ha j
  simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,h b a ha j,h' b a ha j]

theorem Trace.smul (h : C.Trace f F B) (c : ℂ) :
    C.Trace f (c • F) (c • B) := by
  intro b a ha j
  simp only [Pi.smul_apply,smul_eq_mul,h b a ha j,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

end Schubert.BHol.Cover
