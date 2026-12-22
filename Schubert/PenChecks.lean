module

public import Schubert.PenTheorem

@[expose] public section

/-! # Consequences and boundary checks

Show that the two analytic powers distinguish exactly the regular
solutions. Test a moving maximal condition with nontrivial monodromy
and the opposite case of an entirely maximal list.
-/

noncomputable section
namespace Schubert.OneInput
open PenFlag PenMember Global Intrinsic Topology
open scoped Classical

variable {α β ι : Type} [Fintype α] [Fintype β] {a : ι → ℕ} {i : ι}
    {P : Flag ℂ α β a i} {d : ℕ} {z : Total P}

theorem LocalPower.one (h : LocalPower z 1) : IsLocalHomeomorphOn (projection P) {z} := by
  obtain ⟨g,A,U,h0,f,_,og,_,_,_,op,emb,cen,act⟩ := h
  have eq : projection P ∘ f = g ∘ Subtype.val := by
    funext s
    change (f s).val.1 = _
    rw [act,pow_one]
    rfl
  rw [← cen]
  exact ordinary_of_section _ f emb (eq.symm ▸ og.comp op.isOpenEmbedding_subtypeVal) _

theorem LocalPower.two (h : LocalPower z 2) : IndexTwo (projection P) z := by
  obtain ⟨g,A,U,h0,f,_,og,_,_,_,op,emb,cen,act⟩ := h
  exact ⟨g,U,h0,f,og,op,emb,cen,fun s => by
    change (f s).val.1 = _
    rw [act]⟩

variable [Fintype ι]

theorem PencilTheorem.powers_iff (h : PencilTheorem P d)
    (cap : ∀ j, a j ≤ Fintype.card β)
    (total : ∑ j, a j = Fintype.card α * Fintype.card β)
    (y : Total P) :
    (LocalPower y 1 ↔ Regular y.val.2.toSubmodule (underlying (projection P y).val)) ∧
    (LocalPower y 2 ↔ ¬ Regular y.val.2.toSubmodule (underlying (projection P y).val)) := by
  rw [h.regular_iff y]
  exact ⟨⟨LocalPower.one,h.ordinary_chart cap total y⟩,
    ⟨fun h => h.two.ramified,h.double_chart y⟩⟩

end Schubert.OneInput

namespace Schubert.PencilChecks
open PenFlag OneInput Divisorial
open scoped Classical

def mixed : Fin 5 → ℕ := fun j => if j = 0 then 2 else 1

/-- A genuinely ramified pencil in the maximal input. Its lower bound
has dimension zero. The critical point lies in the actual total space. -/
theorem maximal :
    ∃ P : Flag ℂ (Fin 3) (Fin 2) mixed 0, P.lo = ⊥ ∧
      PencilTheorem P (sheetCount ℂ (Fin 3) (Fin 2) mixed (by decide)) ∧
      ∃ z : Total P, LocalPower z 2 := by
  have hk : 0 < Fintype.card (Fin 3) := by decide
  have hm : 0 < Fintype.card (Fin 2) := by decide
  have pos : ∀ i, 0 < mixed i := by decide
  have cap : ∀ i, mixed i ≤ Fintype.card (Fin 2) := by decide
  have total : ∑ i, mixed i = Fintype.card (Fin 3) * Fintype.card (Fin 2) := by decide
  obtain ⟨d,small,_⟩ := degree_classification ℂ hk hm pos cap total
  have ns : ¬ Boundary.Small (Fintype.card (Fin 3)) (Fintype.card (Fin 2)) mixed := by
    unfold Boundary.Small
    decide
  obtain ⟨U,⟨⟨P,hp⟩,_⟩,good⟩ := OneInput.main hk hm pos cap total 0
  have H := good P hp
  obtain ⟨b,hb⟩ := H.nonempty_iff.mpr (lt_of_le_of_ne d (fun h => ns (small.mp h.symm)))
  obtain ⟨z,_,bad⟩ := (H.branch_iff b).mp hb
  refine ⟨P,?_,H,z,H.double_chart z bad⟩
  exact Submodule.finrank_eq_zero.mp (P.dim_lo.trans (by decide))

def full : Fin 2 → ℕ := fun _ => 2

/-- For two maximal inputs in Gr(2,4) the whole projection is a
homeomorphism for a general pencil moving either input. -/
theorem all_maximal (i : Fin 2) :
    ∃ U : Set (Flag ℂ (Fin 2) (Fin 2) full i), General U ∧
      ∀ P ∈ U, (branchValues P) = ∅ ∧ ∃ e : Total P ≃ₜ Base P, ⇑e = projection P := by
  have hk : 0 < Fintype.card (Fin 2) := by decide
  have pos : ∀ i, 0 < full i := by decide
  have cap : ∀ i, full i ≤ Fintype.card (Fin 2) := by decide
  have total : ∑ i, full i = Fintype.card (Fin 2) * Fintype.card (Fin 2) := by decide
  have one := (degree_classification ℂ hk hk pos cap total).2.1.mpr
    (by unfold Boundary.Small; decide)
  obtain ⟨U,gen,good⟩ := OneInput.main hk hk pos cap total i
  rw [one] at good
  refine ⟨U,gen,fun P hp => ⟨Set.not_nonempty_iff_eq_empty.mp ?_,(good P hp).degree_one⟩⟩
  exact fun ne => lt_irrefl _ ((good P hp).nonempty_iff.mp ne)

end Schubert.PencilChecks
