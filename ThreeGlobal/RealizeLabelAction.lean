module

public import ThreeGlobal.RealizeLabels

/-!
# The joint outer action including prescribed lifts to the total field
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Realize

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Place ThreePlane.Bridge MvPolynomial

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K L]
  {d n k m : ℕ}

namespace Spread

open Letters ThreePlane.Pair

variable {N j : ℕ} {x : Raw N → E} {w : Aux n N → E} {z : Address ι n N → E}
  {y : ShortValues L ι n N j} {G : Fin 4 → Space L n N}
  [Algebra K E] [Algebra E L] [IsScalarTower K E L]

variable {e : Four.Family K N}

theorem label_move [Fintype ι] [CharZero K] [IsAlgClosed K] [IsAlgClosed L]
    (c : SquareFrame K x) (he : Four.Compatible e) (hj : j ≤ N)
    (hi : AlgebraicIndependent K (Sum.elim x (Sum.elim w z)))
    (hy : AlgebraicIndependent E y) (p : Equiv.Perm (Fin N)) :
    ∃ τ : L ≃ₐ[K] L, Fixes τ (pack (mapped L x) (mapped L w) (mapped L z) y) ∧
      ∀ S, conjugatePlane τ (labelOver L c w e j hj S) =
        labelOver L c w e j hj (subsetAction (Fin N) j p S) := by
  obtain ⟨σ,hσ⟩ := he.lifts p
  obtain ⟨τ,hr,ht,hy',hτ⟩ := c.lift (chart_over c.chart) hi hy σ
  have hw : Fixes τ (mapped L w) := fun i => ht (.inl i)
  have hz : Fixes τ (mapped L z) := fun i => ht (.inr i)
  refine ⟨τ,fix_pack hr hw hz hy',fun S => ?_⟩
  have eq : (e j hj).symm (subsetAction (Fin N) j p S) =
      Four.act K N j σ ((e j hj).symm S) := by
    apply (e j hj).injective
    rw [hσ,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rw [labelOver_eq,labelOver_eq,conjugate_map_of_commute τ (fixed_U τ hw),eq,
    image_conjugate (embedding L c) σ τ hτ]
  rfl

abbrev Level (N j : ℕ) := Subsets (Fin N) j

structure LabelAction (K : Type) [Field K] [Algebra K L]
    (X : Address ι n N → L) (o : Level N j ≃ {T // Outside G j T}) : Prop where
  pos : Position G
  stable : ∀ τ : L ≃ₐ[K] L, Fixes τ X →
    conjugatePlane τ (residual G) = residual G
  upper : ∀ τ : L ≃ₐ[K] L, Fixes τ X → ∃ p, ∀ S,
    conjugatePlane τ (o S).val = (o (subsetAction (Fin N) j p S)).val
  lifts : ∀ p, ∃ τ : L ≃ₐ[K] L, Fixes τ X ∧ ∀ S,
    conjugatePlane τ (o S).val = (o (subsetAction (Fin N) j p S)).val

theorem label_action [Fintype ι] [CharZero K] [IsAlgClosed K] [IsAlgClosed E] [IsAlgClosed L]
    (lo : 1 ≤ j) (hj : j ≤ N)
    (hi : AlgebraicIndependent K (Sum.elim x (Sum.elim w z)))
    (hy : AlgebraicIndependent E y)
    (eq : G = planes (mapped L x) (mapped L w)) :
    ∃ (o : Level N j ≃ {T // Outside G j T}) (A : Level N j → Space E n N),
      LabelAction K (pack (mapped L x) (mapped L w) (mapped L z) y) o ∧
      (∀ S, planeOver (algebraMap E L) (A S) = (o S).val) ∧
      planeOver (algebraMap E L) (Z w).mulVecLin.range = residual G := by
  subst G
  have hx : AlgebraicIndependent K x := hi.comp Sum.inl Sum.inl_injective
  have hw : AlgebraicIndependent K w :=
    hi.comp (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective)
  obtain ⟨c⟩ := square_exists hx
  obtain ⟨e,he⟩ := Four.family K N
  have hs := label_surj (L := L) c e hx hw
  have inc := label_incidence (L := L) c hw he
  let f : Level N j → {T // Outside (planes (mapped L x) (mapped L w)) j T} :=
    fun S => ⟨_,(hs j hj _).mpr ⟨S,rfl⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · intro S T h
      have e : labelOver L c w e j hj S = labelOver L c w e j hj T := congrArg Subtype.val h
      exact Subtype.ext (Finset.Subset.antisymm ((inc _ _ _ _ S T).mp e.le)
        ((inc _ _ _ _ T S).mp e.ge))
    intro T
    obtain ⟨S,eq⟩ := (hs j hj T.val).mp T.property
    exact ⟨S,Subtype.ext eq⟩
  obtain ⟨pos,hm,_,_⟩ := geometry (mapped_free hx) (mapped_free hw) hj (overFrame_mid (L := L) c)
  refine ⟨Equiv.ofBijective f bij,label c w e j hj,⟨pos,?_,?_,label_move c he hj hi hy⟩,
    fun _ => rfl,?_⟩
  · intro τ fix
    have h := fixed_planes τ (unpack_fix fix).2
    rw [residual,conjugatePlane_inf,h,h]
  · intro τ fix
    obtain ⟨p,hp⟩ := induced_letters hs inc (lo.trans hj) τ (fixed_planes τ (unpack_fix fix).2)
    exact ⟨p,hp j hj⟩
  rw [hm,← range_over]
  rfl

end Spread
end ThreePlane.Exchange.Realize
