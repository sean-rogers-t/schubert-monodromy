module

public import ThreeGlobal.RealizeSquareFrame
public import ThreeGlobal.RankObstructionField
public import ThreeGlobal.DualPartition
public import Mathlib.FieldTheory.IsAlgClosed.Classification

/-!
# Independent covector arrays and the geometric flag fiber

Complete an independent family of covectors over an uncountable
algebraically closed field using entries in the same field. The resulting column
flags test the solution plane by containment and one additional rank
inequality at each label.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR

open Cardinal Module ThreePlane.Exchange ThreePlane.Frame
open ThreePlane.Duality

variable {K L I J ι : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]

theorem infinite_trdeg [Countable K] [Uncountable L] : ℵ₀ ≤ Algebra.trdeg K L := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K L
  have e := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ hs mk_le_aleph0 aleph0_lt_mk
  rw [← hs.cardinalMk_eq_trdeg,← e]
  exact aleph0_lt_mk.le

theorem extend_free [Countable K] [Uncountable L] [Finite I] [Finite J]
    {x : I → L} (free : AlgebraicIndependent K x) {u : I → J} (inj : Function.Injective u) :
    ∃ z : J → L, AlgebraicIndependent K z ∧ ∀ i, z (u i) = x i := by
  classical
  let S := Set.range u
  let e : I ⊕ ↥(Sᶜ) ≃ J := (Equiv.sumCongr (Equiv.ofInjective u inj) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl S)
  obtain ⟨y,hy⟩ := Obstruction.fresh_over ↥(Sᶜ) (infinite_trdeg (K := K) (L := L)) x
  have h : AlgebraicIndependent K (Sum.elim y x) := by
    apply free.sumElim_of_tower _ hy
    intro t ht
    exact ⟨⟨t,IntermediateField.subset_adjoin K _ ht⟩,rfl⟩
  let d := e.symm.trans (Equiv.sumComm _ _)
  refine ⟨_,h.comp d d.injective,fun i => ?_⟩
  have eq : e (.inl i) = u i := rfl
  rw [← eq,Function.comp_apply]
  simp [d]

variable {n m : ℕ}

omit [IsAlgClosed L] in
/-- A codimension-two plane satisfies the transposed condition precisely
when it contains the smaller step and fails to span with the larger one. -/
theorem two_row_rank {a : Fin 2 → ℕ} (hn : n = 2 + m) (ha : Antitone a)
    (hb : ∀ j, a j ≤ m) (g : Frame L (Fin n)) {H : Submodule L (Fin n → L)}
    (hH : finrank L H + 2 = n) :
    (∀ l : Fin m, l.val + 1 ≤ finrank L ↥(H ⊓ flag g (prescribedPivots 2 (transpose m a) l))) ↔
      flag g (a 1) ≤ H ∧ H ⊔ flag g (a 0 + 1) ≠ ⊤ := by
  let r := fun t => n - finrank L ↥(H ⊔ flag g (n-t))
  have hr : MonotoneOn r (Set.Iic n) := by
    intro t _ u _ h
    exact Nat.sub_le_sub_left (Submodule.finrank_mono
      (sup_le_sup_left (flag_mono g (Nat.sub_le_sub_left h n)) H)) n
  have hrel (t : ℕ) (ht : t ≤ n) :
      finrank L ↥(H ⊓ flag g (n-t)) + t = m + r t := by
    have e := Submodule.finrank_sup_add_finrank_inf_eq H (flag g (n-t))
    rw [flag_dim,min_eq_left (Nat.sub_le _ _)] at e
    have le := (H ⊔ flag g (n-t)).finrank_le
    rw [finrank_pi,Fintype.card_fin] at le
    unfold r
    omega
  have h := rank_iff hn ha hb hr
    ((intersectionRank_mono H (flag_mono g)).monotoneOn _) hrel
  unfold intersectionRank at h
  rw [← h,Fin.forall_fin_two]
  have e₀ : n - prescribedPivots m a 0 = a 0 + 1 := by
    have := hb 0
    unfold prescribedPivots
    simp only [Fin.val_zero]
    omega
  have e₁ : n - prescribedPivots m a 1 = a 1 := by
    have := hb 1
    unfold prescribedPivots
    simp only [Fin.val_one]
    omega
  unfold r
  rw [e₀,e₁,Fin.val_zero,Fin.val_one]
  rw [and_comm]
  apply and_congr
  · constructor
    · intro h
      have eq : H = H ⊔ flag g (a 1) :=
        Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)
      exact sup_eq_left.mp eq.symm
    · intro h
      rw [sup_eq_left.mpr h]
      omega
  · rw [Ne,Submodule.eq_top_iff_finrank_eq,finrank_pi,Fintype.card_fin]
    have le := (H ⊔ flag g (a 0 + 1)).finrank_le
    rw [finrank_pi,Fintype.card_fin] at le
    omega

end ThreePlane.Compute.LR
