module

public import Schubert.PenIndex

@[expose] public section

/-! # A transposition supported near any given branch value

This check uses the local square chart after completing the proof of
full monodromy. It does not use normality of the pencil action.
-/

noncomputable section
namespace Schubert.OneInput
open Topology Filter Analytic
open scoped Classical unitInterval

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [T2Space E] [T1Space B]

theorem local_swap {π : E → B} {S : Set B} (cov : IsCoveringMap (S.restrictPreimage π))
    (cont : Continuous π) (bad : Sᶜ.Finite) {d : ℕ}
    (count : ∀ b : S, Finite ((S.restrictPreimage π) ⁻¹' {b}) ∧
      Nat.card ((S.restrictPreimage π) ⁻¹' {b}) = d)
    (b : B) (fin : Finite (π ⁻¹' {b})) (sz : Nat.card (π ⁻¹' {b}) + 1 = d)
    (one : OneDouble π b) (W : Set B) (hw : W ∈ 𝓝 b) :
    ∃ y : S, ∃ γ : Path y y, (∀ t, (γ t).val ∈ W) ∧
      (cov.monodromyPerm y (.of (.mk γ))).IsSwap := by
  obtain ⟨x,hx,⟨g,U,z,f,hg,op,hf,h0,sq⟩,reg⟩ := one
  let F := π ⁻¹' ({b} : Set B)
  let x₀ : F := ⟨x,hx⟩
  let := Fintype.ofFinite ↥F
  have card : Fintype.card {y : F // y ≠ x₀} = d - 2 := by
    rw [Fintype.card_subtype_compl (fun y => y = x₀),Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card]
    exact show Nat.card (π ⁻¹' {b}) - 1 = d - 2 from by omega
  let e := (Fintype.equivFinOfCardEq card).symm
  let w : Fin (d-2) → E := fun j => (e j).val.val
  have hi : Function.Injective w := fun _ _ he => e.injective (Subtype.ext (Subtype.ext he))
  have ho (j) : π (w j) = b := (e j).val.property
  have charts : IsLocalHomeomorphOn π (Set.range w) := by
    rintro _ ⟨j,rfl⟩
    exact reg (w j) (ho j) (fun eq => (e j).property (Subtype.ext eq)) _ rfl
  obtain ⟨V,vo,bv,p,hp,sec,inj⟩ := local_sections π b w hi ho charts
  let q := fun s : ℂ => g (s^2)
  have cq : Continuous q := hg.continuous.comp (continuous_id.pow 2)
  have qb : q 0 = b := (sq ⟨0,z⟩).symm.trans ((congrArg π h0).trans hx)
  let D := Sᶜ \ {b}
  have avoid : Dᶜ ∈ 𝓝 b := (bad.sdiff).isClosed.isOpen_compl.mem_nhds
    (fun hd => hd.2 rfl)
  have nb : q ⁻¹' (W ∩ V ∩ Dᶜ) ∈ 𝓝 (0:ℂ) := by
    apply cq.continuousAt.preimage_mem_nhds
    rw [qb]
    exact inter_mem (inter_mem hw (vo.mem_nhds bv)) avoid
  obtain ⟨t,nt,α,hα⟩ := small_antipodes (s := {(0:ℂ)}ᶜ) (by simp)
    _ (inter_mem (op.mem_nhds z) nb)
  let l : I → U := fun r => ⟨α r,(hα r).1.1⟩
  have cl : Continuous l := α.continuous.subtype_mk _
  have val (r) : π (f (l r)) = q (α r) := sq _
  refine swap_of_lift_near π S cov d count (f ∘ l) (hf.continuous.comp cl)
    (cont.comp (hf.continuous.comp cl)) ?_ ?_ ?_ W ?_ V ?_ p hp sec inj
  · simp only [Function.comp_apply,val,q,α.source,α.target,neg_sq]
  · intro eq
    have e' : α 0 = α 1 := congrArg Subtype.val (hf.injective eq)
    rw [α.source,α.target] at e'
    exact (mul_ne_zero two_ne_zero nt) (by rw [two_mul,← eq_neg_iff_add_eq_zero]; exact e')
  · intro r
    change π (f (l r)) ∈ S
    rw [val]
    by_contra bad'
    apply (hα r).1.2.2
    refine ⟨bad',fun hit => ?_⟩
    have eq : (α r)^2 = (0:ℂ)^2 := hg.injective ((show q (α r) = b from hit).trans qb.symm)
    rw [zero_pow (by decide : 2 ≠ 0)] at eq
    exact (hα r).2 (eq_zero_of_pow_eq_zero eq)
  · intro r
    exact (val r).symm ▸ (show q (α r) ∈ W from (hα r).1.2.1.1)
  · intro r
    exact (val r).symm ▸ (show q (α r) ∈ V from (hα r).1.2.1.2)

end Schubert.OneInput
