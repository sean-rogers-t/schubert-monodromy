module

public import ThreeGlobal.RealizeComposition
public import ThreeGlobal.ExchangeExample

/-!
# Four middle planes embedded in a larger space

The first two planes span the embedded copy of the original space.
Enlarging the other two planes by the same disjoint summand recovers
that summand as their intersection. Inside the embedded space all four
intersection tests coincide with the original rectangle conditions.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Realize

open ThreePlane.Frame Module Submodule

variable {L : Type} [Field L] {n N j : ℕ}
    {F : Fin 4 → Frame L (Fin (N+N))}
    {U : (Fin (N+N) → L) →ₗ[L] (Fin (n+(N+N)) → L)}
    {M : Space L n N} {G : Fin 4 → Space L n N}

private theorem outer_intersection (inj : Function.Injective U) (dis : Disjoint U.range M)
    (P Q : Four.Space N L) :
    P.map U ⊓ (Q.map U ⊔ M) = (P ⊓ Q).map U := by
  have le (R : Four.Space N L) : R.map U ≤ U.range := by
    rw [LinearMap.range_eq_map]
    exact map_mono le_top
  calc
    _ = P.map U ⊓ (U.range ⊓ (Q.map U ⊔ M)) := by
      rw [← inf_assoc,inf_eq_left.mpr (le P)]
    _ = _ := by
      rw [inf_comm U.range,direct_inf (le Q) dis,Submodule.map_inf _ inj]

theorem outer_geometry (hj : j ≤ N)
    (h01 : Disjoint (flag (F 0) N) (flag (F 1) N))
    (h23 : Disjoint (flag (F 2) N) (flag (F 3) N))
    (inj : Function.Injective U) (dis : Disjoint U.range M)
    (e : ∀ i : Fin 4, G i =
      if i.val < 2 then (flag (F i) N).map U else (flag (F i) N).map U ⊔ M) :
    Position G ∧ residual G = M ∧ large G = U.range ∧
      ∀ P : Space L n N, Outside G j P ↔
        ∃ Q : ↥(solutions F (Four.parts N j) (Four.width N j)), Q.val.map U = P := by
  have sum : flag (F 0) N ⊔ flag (F 1) N = ⊤ := by
    apply eq_top_of_finrank_eq
    rw [direct_dim h01,flag_dim,flag_dim,finrank_pi,Fintype.card_fin]
    omega
  have big : large G = U.range := by
    rw [large,e,e,ite_eq_left (by decide),ite_eq_left (by decide),← Submodule.map_sup,sum,
      LinearMap.range_eq_map]
  have small : residual G = M := by
    rw [residual,e,e,ite_eq_right (by decide),ite_eq_right (by decide),
      ← inf_sup_assoc_of_le _ le_sup_right,inf_comm,outer_intersection inj dis,
      disjoint_iff.mp h23.symm,Submodule.map_bot,bot_sup_eq]
  have pos : Position G := by
    constructor
    · rw [disjoint_iff,e,e,ite_eq_left (by decide),ite_eq_left (by decide),
        ← Submodule.map_inf _ inj,disjoint_iff.mp h01,Submodule.map_bot]
    rwa [big,small]
  have iff (Q : Four.Space N L) :
      Outside G j (Q.map U) ↔ Solution F (Four.parts N j) (Four.width N j) Q := by
    have dim (R : Four.Space N L) : finrank L ↥(R.map U) = finrank L R :=
      (equivMapOfInjective U inj R).finrank_eq.symm
    have hit (i) : finrank L ↥(Q.map U ⊓ G i) = finrank L ↥(Q ⊓ flag (F i) N) := by
      by_cases lt : i.val < 2
      · rw [e,ite_eq_left lt,← Submodule.map_inf _ inj,dim]
      rw [e,ite_eq_right lt,outer_intersection inj dis,dim]
    rw [Four.solution_iff hj]
    constructor
    · intro a
      exact ⟨(dim Q).symm.trans a.dim,fun i => (a.meets i).trans_eq (hit i)⟩
    intro a
    refine ⟨?_,(dim Q).trans a.1,fun i => (a.2 i).trans_eq (hit i).symm⟩
    rw [big,LinearMap.range_eq_map]
    exact map_mono le_top
  refine ⟨pos,small,big,fun P => ?_⟩
  constructor
  · intro h
    have eq : (P.comap U).map U = P := map_comap_eq_self (h.le.trans_eq big)
    exact ⟨⟨P.comap U,(iff (P.comap U)).mp (eq.symm ▸ h)⟩,eq⟩
  rintro ⟨Q,rfl⟩
  exact (iff _).mpr Q.property

end ThreePlane.Exchange.Realize
