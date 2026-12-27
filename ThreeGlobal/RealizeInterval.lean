module

public import ThreeGlobal.RealizeSplit

/-!
# Passing a flag through the interval A ≤ A ⊔ M

The induced step in M is (A ⊔ F) ⊓ M. Its intersection dimensions
measure exactly the Schubert incidence of a lift A ⊔ D.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open Module Submodule

variable {L V : Type} [Field L] [AddCommGroup V] [Module L V]
  {A M D F : Submodule L V}

def interval (A M F : Submodule L V) := (A ⊔ F) ⊓ M

theorem interval_mono (A M : Submodule L V) : Monotone (interval A M) :=
  fun _ _ h => inf_le_inf_right _ (sup_le_sup_left h A)

theorem interval_le (A M F : Submodule L V) : interval A M F ≤ M := inf_le_right

/-- Distinct possible outer planes give separated intervals. -/
theorem intervals_separated {G : Fin 4 → Submodule L V} {u : ℕ}
    [FiniteDimensional L V] (pos : Position G) (out : Outside G u A) (other : Outside G u F)
    (ne : A ≠ F) : ¬ F ≤ A ⊔ residual G := by
  intro le
  have inc := le_inf le other.le
  rw [direct_inf out.le pos.split] at inc
  exact ne (eq_of_le_of_finrank_le inc (out.dim.trans other.dim.symm).le).symm

variable [FiniteDimensional L V]

theorem lift_rank (dis : Disjoint A M) (le : D ≤ M) (good : Disjoint A F) :
    finrank L ↥((A ⊔ D) ⊓ F) = finrank L ↥(D ⊓ interval A M F) := by
  have left : (A ⊔ D) ⊓ (A ⊔ F) = A ⊔ (D ⊓ interval A M F) := by
    rw [sup_inf_assoc_of_le _ le_sup_left,interval,inf_left_comm D,inf_eq_left.mpr le,
      inf_comm (A ⊔ F)]
  have right : (A ⊔ D) ⊓ (A ⊔ F) = A ⊔ ((A ⊔ D) ⊓ F) := by
    rw [inf_comm (A ⊔ D),sup_inf_assoc_of_le _ le_sup_left,inf_comm F]
  have eq := congrArg (fun U : Submodule L V => finrank L U) (right.symm.trans left)
  rw [direct_dim (good.mono_right inf_le_right),
    direct_dim (dis.mono_right (inf_le_left.trans le))] at eq
  exact Nat.add_left_cancel eq

/-- Full dimension of an induced step follows from the two transversality
conditions on the small and large flag steps. -/
theorem interval_dim {E : Submodule L V} {n q t : ℕ}
    (dis : Disjoint A M) (good : Disjoint A F) (start : E ≤ F)
    (initial : IsCompl (A ⊔ M) E) (dim : finrank L M = n)
    (de : finrank L E = q) (df : finrank L F = q+t) :
    finrank L ↥(interval A M F) = t := by
  have all : (A ⊔ F) ⊔ M = ⊤ := by
    apply top_unique
    rw [← initial.sup_eq_top]
    exact sup_le (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
      (start.trans (le_sup_right.trans le_sup_left))
  have old := direct_dim initial.disjoint
  rw [initial.sup_eq_top,direct_dim dis,dim,de] at old
  have eq := finrank_sup_add_finrank_inf_eq (A ⊔ F) M
  rw [all,direct_dim good,dim,df] at eq
  unfold interval
  omega

end ThreePlane.Exchange.Realize
