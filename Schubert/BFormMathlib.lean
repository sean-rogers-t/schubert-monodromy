module

public import Schubert.BFormCanonical
public import Mathlib.Analysis.Meromorphic.Order

@[expose] public section

/-! # Comparison with Mathlib's meromorphic order -/

noncomputable section
namespace Schubert.BForm

variable {Y : Type*} [TopologicalSpace Y] {e : Y → OpenPartialHomeomorph Y ℂ}
    {c : Y → ℂ} {n n' : Y → ℤ}

/-- The stipulated order is precisely the meromorphic order of the coefficient
of the differential, including at every pole. The order of a zero germ is
infinite, so such a germ is excluded. -/
theorem hasOrder_iff :
    HasOrder e c n ↔ ∀ y, MeromorphicAt (coeff e c y) 0 ∧
      meromorphicOrderAt (coeff e c y) 0 = (n y : WithTop ℤ) := by
  constructor
  · intro h y
    obtain ⟨u,a,v,b⟩ := h y
    have m : MeromorphicAt (coeff e c y) 0 :=
      MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mpr
        ⟨n y,u,a,by simpa only [sub_zero,smul_eq_mul] using b⟩
    exact ⟨m,(meromorphicOrderAt_eq_int_iff m).mpr
      ⟨u,a,v,by simpa only [sub_zero,smul_eq_mul] using b⟩⟩
  intro h y
  obtain ⟨u,a,v,b⟩ := (meromorphicOrderAt_eq_int_iff (h y).1).mp (h y).2
  exact ⟨u,a,v,by simpa only [sub_zero,smul_eq_mul] using b⟩

theorem HasOrder.unique (h : HasOrder e c n) (h' : HasOrder e c n') : n = n' :=
  funext fun y => WithTop.coe_inj.mp (((hasOrder_iff.mp h y).2).symm.trans
    (hasOrder_iff.mp h' y).2)

end Schubert.BForm
