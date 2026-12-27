module

public import ThreeGlobal.RealizeConditions
import Mathlib.Tactic.FinCases

/-!
# The direct sum forced by four rectangle conditions

Only disjointness of the two small spaces and disjointness of their sum
from the intersection of the two large spaces are needed here.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open Module Submodule

variable {L V : Type} [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V]
  {H A D U M : Submodule L V} {G : Fin 4 → Submodule L V} {k u : ℕ}

def large (G : Fin 4 → Submodule L V) := G 0 ⊔ G 1
def residual (G : Fin 4 → Submodule L V) := G 2 ⊓ G 3

structure Position (G : Fin 4 → Submodule L V) : Prop where
  first : Disjoint (G 0) (G 1)
  split : Disjoint (large G) (residual G)

structure Base (G : Fin 4 → Submodule L V) (k u : ℕ) (H : Submodule L V) : Prop where
  dim : finrank L H = k+(u+u)
  low : ∀ i : Fin 4, i.val < 2 → u ≤ finrank L ↥(H ⊓ G i)
  high : ∀ i : Fin 4, ¬i.val < 2 → k+u ≤ finrank L ↥(H ⊓ G i)

structure Outside (G : Fin 4 → Submodule L V) (u : ℕ) (A : Submodule L V) : Prop where
  le : A ≤ large G
  dim : finrank L A = u+u
  meets : ∀ i, u ≤ finrank L ↥(A ⊓ G i)

theorem direct_dim (dis : Disjoint A D) : finrank L ↥(A ⊔ D) = finrank L A + finrank L D := by
  have h := finrank_sup_add_finrank_inf_eq A D
  rwa [disjoint_iff.mp dis,finrank_bot,add_zero] at h

omit [FiniteDimensional L V] in
theorem direct_inf (le : A ≤ U) (dis : Disjoint U D) : (A ⊔ D) ⊓ U = A := by
  rw [sup_inf_assoc_of_le _ le,disjoint_iff.mp dis.symm,sup_bot_eq]

theorem direct_slice (hm : D ≤ M) (dis : Disjoint A D) :
    finrank L ↥((A ⊔ D) ⊓ M) = finrank L D + finrank L ↥(A ⊓ M) := by
  rw [sup_comm,sup_inf_assoc_of_le _ hm]
  exact direct_dim (dis.symm.mono_right inf_le_left)

omit [FiniteDimensional L V] in
theorem small_le (i : Fin 4) (lt : i.val < 2) : G i ≤ large G := by
  fin_cases i
  · exact le_sup_left
  · exact le_sup_right
  all_goals contradiction

omit [FiniteDimensional L V] in
theorem residual_le (i : Fin 4) (ge : ¬i.val < 2) : residual G ≤ G i := by
  fin_cases i
  · exact (ge (by decide)).elim
  · exact (ge (by decide)).elim
  · exact inf_le_left
  · exact inf_le_right

theorem Base.dimensions (hit : Base G k u H) (pos : Position G) :
    finrank L ↥(H ⊓ large G) = u+u ∧ finrank L ↥(H ⊓ residual G) = k ∧
    H = (H ⊓ large G) ⊔ (H ⊓ residual G) := by
  have outer : u+u ≤ finrank L ↥(H ⊓ large G) := by
    have le : H ⊓ G 0 ⊔ H ⊓ G 1 ≤ H ⊓ large G := sup_le
      (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)
    have r := finrank_mono le
    rw [direct_dim (pos.first.mono inf_le_right inf_le_right)] at r
    exact (Nat.add_le_add (hit.low 0 (by decide)) (hit.low 1 (by decide))).trans r
  have inner : k ≤ finrank L ↥(H ⊓ residual G) := by
    have lo := Nat.add_le_add (hit.high 2 (by decide)) (hit.high 3 (by decide))
    rw [← finrank_sup_add_finrank_inf_eq,← inf_inf_distrib_left] at lo
    have ub := finrank_mono (show H ⊓ G 2 ⊔ H ⊓ G 3 ≤ H from sup_le inf_le_left inf_le_left)
    rw [hit.dim] at ub
    unfold residual
    omega
  have le : (H ⊓ large G) ⊔ (H ⊓ residual G) ≤ H := sup_le inf_le_left inf_le_left
  have add := direct_dim (pos.split.mono (show H ⊓ large G ≤ large G from inf_le_right)
    (show H ⊓ residual G ≤ residual G from inf_le_right))
  have ub := finrank_mono le
  have := hit.dim
  exact ⟨by omega,by omega,(eq_of_le_of_finrank_le le (by omega)).symm⟩

theorem Base.factor (hit : Base G k u H) (pos : Position G) :
    Outside G u (H ⊓ large G) ∧ finrank L ↥(H ⊓ residual G) = k ∧
    H = (H ⊓ large G) ⊔ (H ⊓ residual G) := by
  obtain ⟨ha,hd,eq⟩ := hit.dimensions pos
  refine ⟨⟨inf_le_right,ha,fun i => ?_⟩,hd,eq⟩
  by_cases lt : i.val < 2
  · rw [inf_assoc,inf_eq_right.mpr (small_le i lt)]
    exact hit.low i lt
  have h := hit.high i lt
  rw [eq,direct_slice (inf_le_right.trans (residual_le i lt))
    (pos.split.mono inf_le_right inf_le_right),hd] at h
  omega

theorem Outside.base (out : Outside G u A) (pos : Position G)
    (le : D ≤ residual G) (hd : finrank L D = k) : Base G k u (A ⊔ D) := by
  have dis := pos.split.mono out.le le
  constructor
  · rw [direct_dim dis,out.dim,hd,add_comm]
  · exact fun i _ => (out.meets i).trans (finrank_mono (inf_le_inf_right _ le_sup_left))
  intro i ge
  rw [direct_slice (le.trans (residual_le i ge)) dis,hd]
  exact Nat.add_le_add_left (out.meets i) k

end ThreePlane.Exchange.Realize
