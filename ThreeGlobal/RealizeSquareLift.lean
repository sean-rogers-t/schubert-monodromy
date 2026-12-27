module

public import ThreeGlobal.RealizeSquareFrame

/-!
# Lifting the outer level while fixing the parameters of the inner flags
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Realize

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Place ThreePlane.Bridge MvPolynomial

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K L]
  {d n k m : ℕ}

variable {J I : Type} [Algebra K E] [Algebra E L] [IsScalarTower K E L]
  {x : Short E ι n n} {t : J → E} {y : I → L}

abbrev mapped (L : Type) [Field L] [Algebra E L] (t : J → E) :=
  algebraMap E L ∘ t

theorem Fixes.mapped_adjoin {τ : L ≃ₐ[K] L} (fix : Fixes τ (mapped L t))
    {z : E} (hz : z ∈ IntermediateField.adjoin K (Set.range t)) :
    τ (algebraMap E L z) = algebraMap E L z := by
  induction hz using IntermediateField.adjoin_induction with
  | mem z hz =>
    obtain ⟨j,rfl⟩ := hz
    exact fix j
  | algebraMap k =>
    rw [← IsScalarTower.algebraMap_apply]
    exact τ.commutes k
  | add _ _ _ _ p q => rw [map_add,map_add,p,q]
  | mul _ _ _ _ p q => rw [map_mul,map_mul,p,q]
  | inv _ _ p => rw [map_inv₀,map_inv₀,p]

theorem SquareFrame.lift [Finite J] [Finite I] [Fintype ι] [CharZero K]
    [IsAlgClosed K] [IsAlgClosed L]
    (c : SquareFrame K x) (hc : Chart K (mapped L (coords c.y))
      ((IsScalarTower.toAlgHom K E L).comp c.f))
    (hi : AlgebraicIndependent K (Sum.elim x t)) (hy : AlgebraicIndependent E y)
    (σ : GalCell K ι n) :
    ∃ τ : L ≃ₐ[K] L, Fixes τ (mapped L x) ∧ Fixes τ (mapped L t) ∧ Fixes τ y ∧
      ∀ z, τ (algebraMap E L (c.f z)) = algebraMap E L (c.f (σ z)) := by
  have hf := joint_free (substitute hi c.same) hy
  let u : ↥(strictIndices ι n) → I ⊕ (Entry ι (Fin n) n ⊕ J) :=
    Sum.inr ∘ Sum.inl ∘ Subtype.val
  have inj : Function.Injective u := Sum.inr_injective.comp
    (Sum.inl_injective.comp Subtype.val_injective)
  obtain ⟨τ,hτ,hfix⟩ := subtuple_lift inj hf rfl hc σ
  have fix : Fixes τ (mapped L c.y) := fun i => hfix (.inr (.inl i))
  refine ⟨τ,fun i => ?_,fun i => hfix (.inr (.inr i)),fun i => hfix (.inl i),hτ⟩
  apply fix.mapped_adjoin
  rw [c.same]
  exact IntermediateField.subset_adjoin _ _ (Set.mem_range_self _)

theorem sum_assoc_free {B : Type} {a : I → L} {b : J → L} {c : B → L}
    (h : AlgebraicIndependent K (Sum.elim a (Sum.elim b c))) :
    AlgebraicIndependent K (Sum.elim (Sum.elim a b) c) := by
  have e : Sum.elim a (Sum.elim b c) ∘ Equiv.sumAssoc I J B = Sum.elim (Sum.elim a b) c := by
    ext i
    rcases i with (i|i)|i <;> rfl
  rw [← e]
  exact h.comp _ (Equiv.sumAssoc I J B).injective

end ThreePlane.Exchange.Realize
