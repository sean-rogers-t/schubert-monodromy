module

public import Schubert.PenHolomorphic
public import Schubert.PenSliceRange

@[expose] public section

/-! # Reading the pencil theorem on the actual solution curve

Two convenient consequences give the sizes of all fibers and the
action under any numbering. The final statement joins the ordered
generality, the scheme open and the local analytic conclusions.
-/

noncomputable section
namespace Schubert.OneInput
open PenFlag PenMember FrameMap Analytic Global Intrinsic
open scoped Classical

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    {i : ι} {P : Flag ℂ α β a i} {d : ℕ}

theorem PencilTheorem.fiber_size (h : PencilTheorem P d) (b : Base P) :
    Finite (projection P ⁻¹' {b}) ∧
    Nat.card (projection P ⁻¹' {b}) + (if b ∈ branchValues P then 1 else 0) = d := by
  by_cases hb : b ∈ branchValues P
  · obtain ⟨_,simple,num,_⟩ := h.simple b hb
    have := simple.1
    refine ⟨Finite.of_equiv _ (allSolutions P b).symm,?_⟩
    rwa [ite_eq_left hb,Nat.card_congr (allSolutions P b)]
  obtain ⟨_,_,count⟩ := h.monodromy
  let y : ordinaryBase P := ⟨b,of_not_not hb⟩
  obtain ⟨fin,size,_⟩ := count y
  let e := PenMotion.fiberEquiv (projection P) (ordinaryBase P) y
  exact ⟨Finite.of_equiv _ e,by rw [ite_eq_right hb,add_zero]; exact (Nat.card_congr e).symm.trans size⟩

theorem PencilTheorem.onto (h : PencilTheorem P d) :
    Function.Surjective (projection P) := by
  have pos : 0 < d := by
    obtain ⟨z⟩ := h.pathConnected.nonempty
    obtain ⟨fin,size⟩ := h.fiber_size (projection P z)
    have nz : 0 < Nat.card (projection P ⁻¹' {projection P z}) := Nat.card_pos_iff.mpr
      ⟨⟨⟨z,rfl⟩⟩,fin⟩
    omega
  intro b
  obtain ⟨fin,size⟩ := h.fiber_size b
  have nz : 0 < Nat.card (projection P ⁻¹' {b}) := by
    split at size
    · have := h.nonempty_iff.mp ⟨b,by assumption⟩
      omega
    omega
  obtain ⟨z⟩ := (Nat.card_pos_iff.mp nz).1
  exact ⟨z.val,z.property⟩

/-- Every permutation of d labels occurs, no matter how the solution
planes at the chosen base point are numbered. -/
theorem PencilTheorem.numbered (h : PencilTheorem P d)
    (cov : IsCoveringMap (restriction P)) (b : ordinaryBase P) :
    let S := Solutions (Fintype.card α) (underlying b.val.val)
    Nonempty (S ≃ Fin d) ∧
      ∀ e : S ≃ Fin d, Function.Surjective
        (((sheets P b).trans e).permCongrHom.toMonoidHom.comp (cov.monodromyPerm b)) := by
  obtain ⟨_,_,count⟩ := h.monodromy
  obtain ⟨fin,size,full,_⟩ := count b
  let := Fintype.ofFinite ↥(restriction P ⁻¹' {b})
  let f := Fintype.equivFinOfCardEq (by rwa [← Nat.card_eq_fintype_card] :
    Fintype.card ↥(restriction P ⁻¹' {b}) = d)
  exact ⟨⟨(sheets P b).symm.trans f⟩,fun e =>
    ((sheets P b).trans e).permCongrHom.surjective.comp full⟩

end Schubert.OneInput

namespace Schubert.Special
open OneInput PenFlag Presentation

/-- For every moving index, including a moving maximal condition.
The joint open also comes from a scheme open, and the flag may
alternatively be chosen after fixing a general stationary tuple. -/
theorem one_input (k m s : ℕ) (a : Fin s → ℕ)
    (hk : 0 < k) (hm : 0 < m)
    (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ m) (total : ∑ i, a i = k*m) :
    letI : NeZero k := ⟨hk.ne'⟩
    let z := integrate k m (∏ i, sigma k m (a i))
    let d := z.toNat
    0 < z ∧ (d = 1 ↔ s ≤ k + 1 ∨ k ≤ (Finset.univ.filter fun i => a i = m).card + 1) ∧
    ∀ i : Fin s, InOrder (α:=Fin k) (β:=Fin m) (a:=a) i d ∧
      ∃ U : Set (Flag ℂ (Fin k) (Fin m) a i), General U ∧
        (∃ V : (PenScheme.Ambient ℂ (Fin k) (Fin m) a i).Opens,
          U = PenScheme.point ⁻¹' (V : Set _)) ∧
        ∀ P ∈ U, PencilTheorem P d ∧ Function.Surjective (projection P) ∧
          ∀ y : Total P, (IsLocalHomeomorphOn (projection P) {y} ∧ LocalPower y 1) ∨
            (¬ IsLocalHomeomorphOn (projection P) {y} ∧ LocalPower y 2) := by
  let : NeZero k := ⟨hk.ne'⟩
  have cap' : ∀ j, a j ≤ Fintype.card (Fin m) := by simpa
  have total' : ∑ j, a j = Fintype.card (Fin k) * Fintype.card (Fin m) := by simpa
  obtain ⟨hp,one,ok⟩ := pencil k m s a hk hm pos cap total
  refine ⟨hp,one,fun i => ⟨pencil_ordered k m s a hk hm pos cap total i,?_⟩⟩
  obtain ⟨U,h,good⟩ := ok i
  exact ⟨U,h,h.scheme_open,fun P p => ⟨good P p,(good P p).onto,
    (good P p).local_power cap' total'⟩⟩

end Schubert.Special
