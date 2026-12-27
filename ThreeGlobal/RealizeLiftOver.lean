module

public import ThreeGlobal.RealizeTransport

/-!
# Automorphisms of the inner action after enlarging constants
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Realize

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Place ThreePlane.Bridge MvPolynomial

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K L]
  {d n k m : ℕ}

variable {I J : Type} {x : ↥(strictIndices ι n) → L} {f : Generic K ι n →ₐ[K] L}

private theorem algebraic_constants [Algebra K E] (b : E →ₐ[K] L) {e : I → E}
    (he : IsTranscendenceBasis K e) (z : E) :
    IsAlgebraic (Algebra.adjoin K (Set.range (b ∘ e))) (b z) := by
  rw [Set.range_comp,Algebra.adjoin_image]
  let R := Algebra.adjoin K (Set.range e)
  let i := R.equivMapOfInjective b b.injective
  exact Independent.algebraic_map i.toRingEquiv.toRingHom b.toRingHom i.injective
    (fun _ => rfl) (he.isAlgebraic.isAlgebraic z)

variable [IsAlgClosed K] [IsAlgClosed L]

private theorem lift_family {y : J → L}
    (hi : AlgebraicIndependent K (Sum.elim x y))
    (hf : f.toRingHom.comp (algebraMap (CellRing K ι n) (Generic K ι n)) =
      (aeval (R := K) x).toRingHom) (σ : Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n) :
    ∃ τ : L ≃ₐ[K] L, (∀ z, τ (f z) = f (σ z)) ∧ (∀ i, τ (x i) = x i) ∧
      ∀ z, IsAlgebraic (Algebra.adjoin K (Set.range y)) z → τ z = z := by
  obtain ⟨u,hu⟩ := extend_automorphism f (σ.restrictScalars K)
  let R := CellRing K ι n
  let F := CellField K ι n
  let E := Generic K ι n
  have ex (i) : x i = f (algebraMap F E (algebraMap R F (X i))) := by
    rw [← IsScalarTower.algebraMap_apply]
    have e := DFunLike.congr_fun hf (X i)
    change f _ = aeval (R := K) x (X i) at e
    rw [aeval_X] at e
    exact e.symm
  have fix (i) : u (x i) = x i := by
    rw [ex,hu]
    exact congrArg f (σ.commutes _)
  have hx : AlgebraicIndependent K x := hi.comp Sum.inl Sum.inl_injective
  obtain ⟨_,hy⟩ := AlgebraicIndependent.sumElim_iff.mp (Independent.reverse hi)
  obtain ⟨s,hs,ht⟩ := exists_isTranscendenceBasis_superset
    (show AlgebraicIndepOn (Algebra.adjoin K (Set.range x)) id (Set.range y)
      from hy.to_subtype_range)
  obtain ⟨τ,ht,hfix⟩ := Independent.basis_action hx ht u fix
  have hy (z : L) (hz : IsAlgebraic (Algebra.adjoin K (Set.range y)) z) : τ z = z := by
    apply hfix
    refine Independent.algebraic_mono (Algebra.adjoin_mono ?_) hz
    exact fun u hu => ⟨⟨u,hs hu⟩,rfl⟩
  have he (z) := ht _ (algebraic_cell hx hf z)
  refine ⟨τ,fun z => (he z).trans (hu z),fun i => ?_,hy⟩
  rw [ex,he,← ex,fix]


variable [Algebra K E] [Algebra E L] [IsScalarTower K E L]

omit [IsAlgClosed K] [IsAlgClosed L] in
theorem joint_free {e : I → E} {y : J → L} (he : AlgebraicIndependent K e)
    (hy : AlgebraicIndependent E y) :
    AlgebraicIndependent K (Sum.elim y (algebraMap E L ∘ e)) := by
  let b := IsScalarTower.toAlgHom K E L
  have hi : AlgebraicIndependent K (algebraMap E L ∘ e) := he.map (f := b) b.injective.injOn
  exact hi.sumElim_of_tower (fun _ ⟨i,h⟩ => ⟨e i,h⟩) hy

theorem lift_over {y : J → L} {u : ↥(strictIndices ι n) → J}
    (inj : Function.Injective u) (hi : AlgebraicIndependent E y) (eq : x = y ∘ u)
    (hf : Chart K x f) (σ : GalCell K ι n) :
    ∃ τ : L ≃ₐ[E] L, (∀ z, τ (f z) = f (σ z)) ∧ ∀ j, τ (y j) = y j := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K E
  let z : J ⊕ s → L := Sum.elim y (algebraMap E L ∘ (Subtype.val : s → E))
  let v : ↥(strictIndices ι n) → J ⊕ s := Sum.inl ∘ u
  let t := z ∘ (Subtype.val : ↥(Set.range v)ᶜ → J ⊕ s)
  have h : AlgebraicIndependent K (Sum.elim x t) := by
    rw [eq]
    exact split_entries (joint_free hs.1 hi) (Sum.inl_injective.comp inj)
  obtain ⟨τ,ht,hx,hz⟩ := lift_family h hf σ
  have hc (c : E) : τ (algebraMap E L c) = algebraMap E L c := by
    apply hz
    refine Independent.algebraic_mono (Algebra.adjoin_mono ?_)
      (algebraic_constants (IsScalarTower.toAlgHom K E L) hs c)
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨.inr i,by rintro ⟨_,e⟩; cases e⟩,rfl⟩
  refine ⟨AlgEquiv.ofCommutes τ.toRingEquiv hc,ht,fun j => ?_⟩
  by_cases hj : j ∈ Set.range u
  · obtain ⟨i,rfl⟩ := hj
    rw [eq] at hx
    exact hx i
  have hne : Sum.inl j ∉ Set.range v := by
    rintro ⟨i,e⟩
    exact hj ⟨i,Sum.inl.inj e⟩
  let R := Algebra.adjoin K (Set.range t)
  let p : R := ⟨y j,Algebra.subset_adjoin ⟨⟨.inl j,hne⟩,rfl⟩⟩
  exact hz _ (isAlgebraic_algebraMap (A := L) p)

end ThreePlane.Exchange.Realize
