module

public import ThreePlane.Flags
public import ThreePlane.Extract
public import ThreePlane.Trace

/-!
Uniform conormal argument at a framed divisorial point. All flags are
independent, and the prescribed ranks are exact. The common space is built
from a single covector on the target, before a ramified solution is chosen.
-/

@[expose] public section
noncomputable section

namespace ThreePlane

open Module

variable {F V ι J : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Subspace recoverable from the trace representatives on the target. -/
def shared (A : ι → End F V) : Submodule F V := ⨆ i, LinearMap.range (A i)

variable [Fintype ι] [FiniteDimensional F V]

def Represents (ω : Dual F (ι → End F V)) (A : ι → End F V) : Prop :=
  ∀ Y, ω Y = ∑ i, LinearMap.trace F V ((A i).comp (Y i))

variable {ω : Dual F (ι → End F V)} {A : ι → End F V}
  {H : Submodule F V} {U : ι → J → Submodule F V}

omit [FiniteDimensional F V] in
theorem Represents.nonzero (a : Represents ω A) (hn : ω ≠ 0) : ∃ i, A i ≠ 0 := by
  by_contra! hz
  apply hn
  ext Y
  simp [a Y, hz]

omit [FiniteDimensional F V] in
theorem Represents.shared_ne_bot (a : Represents ω A) (hn : ω ≠ 0) : shared A ≠ ⊥ := by
  obtain ⟨i, hi⟩ := a.nonzero hn
  intro heq
  have hl : LinearMap.range (A i) ≤ shared A := le_iSup (fun j => LinearMap.range (A j)) i
  rw [heq, le_bot_iff, LinearMap.range_eq_bot] at hl
  exact hi hl

theorem Represents.rows (a : Represents ω A) (n : Normal H U ω) :
    ∑ i, A i = 0 ∧
      ∀ i, A i ∈ rowSpan (fun j => H ⊓ U i j) (fun j => (H ⊔ U i j).dualAnnihilator) :=
  trace_incidence_annihilator (K := fun i j => H ⊓ U i j) (P := U) (H := H)
    (fun X Y h => (a Y).symm.trans (n.2 X Y h))

theorem Represents.shared_le (a : Represents ω A) (n : Normal H U ω) : shared A ≤ H := by
  refine iSup_le fun i => ?_
  exact (traceRows_range_ker (K := fun j => H ⊓ U i j)
    (D := fun j => (H ⊔ U i j).dualAnnihilator)
    ((a.rows n).2 i) (fun _ => inf_le_left)
    (fun _ => Submodule.dualAnnihilator_anti le_sup_left)).1

variable [LinearOrder J] [Finite J]

/-- Extract one flag step per active row. If a target component vanishes
we pad it with the entire ambient space and the zero covector. -/
theorem Represents.choose_steps (a : Represents ω A) (n : Normal H U ω)
    (hU : ∀ i, Monotone (U i)) {e : V} (he : e ≠ 0) (heH : e ∈ H)
    (hline : shared A ≤ Submodule.span F {e}) :
    ∃ (P : ι → Submodule F V) (φ : ι → Dual F V),
      (∀ i, P i = ⊤ ∨ ∃ j, P i = U i j) ∧ LineData H P e φ ∧
      ∀ Y, ω Y = ∑ i, φ i (Y i e) := by
  classical
  obtain ⟨hsum, hrows⟩ := a.rows n
  obtain ⟨φ, hφ, hrel⟩ := extract_rows_on_support
    (K := fun i j => H ⊓ U i j) (D := fun i j => (H ⊔ U i j).dualAnnihilator)
    (fun i _ _ h => inf_le_inf_left H (hU i h))
    (fun i _ _ h => Submodule.dualAnnihilator_anti (sup_le_sup_left (hU i h) H))
    he hrows hline hsum
  have hex (i : ι) : ∃ P : Submodule F V, (P = ⊤ ∨ ∃ j, P = U i j) ∧
      e ∈ P ∧ ∀ x ∈ H ⊔ P, φ i x = 0 := by
    by_cases ha : A i = 0
    · have hz := (hφ i).2.1.mpr ha
      exact ⟨⊤, Or.inl rfl, Submodule.mem_top, by simp [hz]⟩
    obtain ⟨j, hj, hm⟩ := (hφ i).2.2 ha
    exact ⟨U i j, Or.inr ⟨j, rfl⟩, (show e ∈ H ⊓ U i j from hj.1).2,
      (Submodule.mem_dualAnnihilator _).mp hm⟩
  choose P hsel heP hkill using hex
  obtain ⟨i, hi⟩ := a.nonzero n.1
  refine ⟨P, φ, hsel, ⟨he, heH, heP, ?_, ?_, ⟨i, mt (hφ i).2.1.mp hi⟩, ?_⟩, ?_⟩
  · exact fun j _ hx => hkill j _ ((le_sup_left : H ≤ H ⊔ P j) hx)
  · exact fun j _ hx => hkill j _ ((le_sup_right : P j ≤ H ⊔ P j) hx)
  · intro x
    rw [← LinearMap.sum_apply, hrel, LinearMap.zero_apply]
  intro Y
  rw [a Y]
  refine Finset.sum_congr rfl fun j _ => ?_
  have heq : A j = (φ j).smulRight e := LinearMap.ext (hφ j).1
  rw [heq]
  exact tracePair_smulRight _ _ _

variable {r : ι → J → ℕ} {k : ℕ}

/-- The general conormal dimension estimate in its framed infinitesimal
form, uniform in the ranks and all prescribed nested steps. -/
theorem conormal_dimension (hU : ∀ i, Monotone (U i)) (hk : finrank F H = k)
    (hr : ∀ i j, finrank F ↥(H ⊓ U i j) = r i j) (hd : AllFlags U r k)
    (m : DivisorMotion H U) (n : Normal H U ω) (a : Represents ω A) :
    2 ≤ finrank F (shared A) := by
  by_contra hsmall
  obtain ⟨e, hem, he⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (a.shared_ne_bot n.1)
  have hl : shared A = Submodule.span F {e} := by
    apply Eq.symm
    apply Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hem))
    rw [finrank_span_singleton he]
    omega
  obtain ⟨P, φ, sel, d, hω⟩ := a.choose_steps n hU he (a.shared_le n hem) hl.le
  exact exclude_line d (hd.selected hk hr sel) (m.targetJets n sel d hω) (m.sourceJets sel d)

/-- A single nonzero normal determines a common space in every solution
where it vanishes on the incidence tangent. Only ONE of these solutions
is required to furnish the dimension estimate. -/
theorem shared_from_normal (hU : ∀ i, Monotone (U i)) (hk : finrank F H = k)
    (hr : ∀ i j, finrank F ↥(H ⊓ U i j) = r i j) (hd : AllFlags U r k)
    (m : DivisorMotion H U) (n : Normal H U ω) :
    ∃ A : ι → End F V, Represents ω A ∧ 2 ≤ finrank F (shared A) ∧
      ∀ H' : Submodule F V, Normal H' U ω → shared A ≤ H' := by
  obtain ⟨A, ha, _⟩ := existsUnique_trace_tuple ω
  have a : Represents ω A := ha
  exact ⟨A, a, conormal_dimension hU hk hr hd m n a, fun _ hn => a.shared_le hn⟩

end ThreePlane
