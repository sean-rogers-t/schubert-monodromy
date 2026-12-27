module

public import ThreeGlobal.RealizeAdapted
public import ThreeGlobal.ExchangeIndependent

/-!
# Extending flag-field automorphisms with independent parameters fixed
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Place MvPolynomial

variable {K L E ι J : Type} [Field K] [Field L] [Field E] [Algebra K L]
  [IsAlgClosed L] {n : ℕ}

theorem extend_automorphism [Algebra K E] (f : E →ₐ[K] L) (σ : E ≃ₐ[K] E) :
    ∃ τ : L ≃ₐ[K] L, ∀ z, τ (f z) = f (σ z) := by
  let : Algebra E L := f.toRingHom.toAlgebra
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis E L
  let S := Algebra.adjoin E (Set.range ((↑) : s → L))
  have : IsAlgClosure S L := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let e := hs.1.aevalEquiv
  let b := e.symm.toRingEquiv.trans ((mapAlgEquiv s σ).toRingEquiv.trans e.toRingEquiv)
  let τ := IsAlgClosure.equivOfEquiv L L b
  have eq (z : E) : b (algebraMap E S z) = algebraMap E S (σ z) := by
    change e ((mapAlgEquiv s σ) (e.symm (algebraMap E S z))) = _
    rw [e.symm.commutes,MvPolynomial.algebraMap_eq,mapAlgEquiv_apply,map_C,
      ← MvPolynomial.algebraMap_eq,e.commutes]
    rfl
  have hz (z : E) : τ (f z) = f (σ z) := by
    have h := IsAlgClosure.equivOfEquiv_algebraMap L L b (algebraMap E S z)
    rw [eq] at h
    exact h
  refine ⟨AlgEquiv.ofCommutes τ (fun c => ?_),hz⟩
  rw [← f.commutes c,hz,σ.commutes]

variable {x : ↥(strictIndices ι n) → L} {f : Generic K ι n →ₐ[K] L}

omit [IsAlgClosed L] in
theorem algebraic_cell (hi : AlgebraicIndependent K x)
    (hf : f.toRingHom.comp (algebraMap (CellRing K ι n) (Generic K ι n)) =
      (aeval (R := K) x).toRingHom) (z : Generic K ι n) :
    IsAlgebraic (Algebra.adjoin K (Set.range x)) (f z) := by
  let R := CellRing K ι n
  let E := Generic K ι n
  have : Algebra.IsAlgebraic R E :=
    ⟨fun z => (IsFractionRing.isAlgebraic_iff R (CellField K ι n) E).mpr
      (Algebra.IsAlgebraic.isAlgebraic z)⟩
  rw [Algebra.adjoin_range_eq_range_aeval]
  let u := (aeval (R := K) x).rangeRestrict
  have inj : Function.Injective u := fun _ _ h => hi (congrArg Subtype.val h)
  exact Independent.algebraic_map u.toRingHom f.toRingHom inj
    (fun r => DFunLike.congr_fun hf r) (Algebra.IsAlgebraic.isAlgebraic z)

theorem lift_cell [CharZero K] [IsAlgClosed K] [Finite ι] [Finite J] {y : J → L}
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
  obtain ⟨τ,ht,hy⟩ := independent_action hi u fix
  have hx : AlgebraicIndependent K x := hi.comp Sum.inl Sum.inl_injective
  have he (z) := ht _ (algebraic_cell hx hf z)
  refine ⟨τ,fun z => (he z).trans (hu z),fun i => ?_,hy⟩
  rw [ex,he,← ex,fix]

end ThreePlane.Exchange.Realize
