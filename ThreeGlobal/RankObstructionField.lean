module

public import ThreeGlobal.ExchangeIndependent
public import ThreeGlobal.ExchangePairKernel

/-!
# Specializing coordinates while leaving independent coordinates free

The coefficient coordinates can satisfy arbitrary algebraic relations.
A closed point for their finite type algebra may be taken while all
rational functions in an independent family stay unchanged.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Set Cardinal TensorProduct

variable {K L I J : Type} [Field K] [Field L] [Algebra K L]

theorem fresh (J : Type) [Finite J] (big : ℵ₀ ≤ Algebra.trdeg K L) :
    ∃ y : J → L, AlgebraicIndependent K y := by
  obtain ⟨s,h⟩ := exists_isTranscendenceBasis K L
  have e : #J ≤ #s := (mk_lt_aleph0 J).le.trans (big.trans h.cardinalMk_eq_trdeg.ge)
  obtain ⟨f⟩ : Nonempty (J ↪ s) := e
  exact ⟨_,h.1.comp f f.injective⟩

open scoped IntermediateField.algebraAdjoinAdjoin

theorem fresh_over (J : Type) [Finite J] (big : ℵ₀ ≤ Algebra.trdeg K L) [Finite I] (x : I → L) :
    ∃ y : J → L, AlgebraicIndependent (IntermediateField.adjoin K (range x)) y := by
  apply fresh
  let E := IntermediateField.adjoin K (range x)
  let A := Algebra.adjoin K (range x)
  have : Algebra.FiniteType K A := Algebra.FiniteType.adjoin_of_finite (finite_range x)
  have s : Algebra.trdeg K E < ℵ₀ := by
    rw [← trdeg_add_eq K A, trdeg_eq_zero (R := A), add_zero]
    exact trdeg_lt_aleph0_of_finiteType
  by_contra! l
  exact (add_lt_aleph0 s l).not_ge (by rw [trdeg_add_eq]; exact big)

private theorem basis_covers (E : IntermediateField K L) :
    ∃ (S : Type) (x : S → L), AlgebraicIndependent K x ∧
      Algebra.adjoin K (range x) ≤ E.toSubalgebra ∧ E.toSubalgebra ≤ Independent.closure K x := by
  obtain ⟨s,h⟩ := exists_isTranscendenceBasis K E
  let b : s → E := Subtype.val
  let x := E.val ∘ b
  let A := Algebra.adjoin K (range b)
  let B := Algebra.adjoin K (range x)
  have eb : B ≤ E.toSubalgebra := Algebra.adjoin_le (by
    rintro _ ⟨i,rfl⟩
    exact (b i).prop)
  have be : ∀ t : A, E.val t.val ∈ B := by
    rintro ⟨z,hz⟩
    change E.val z ∈ B
    change z ∈ Algebra.adjoin K (range b) at hz
    induction hz using Algebra.adjoin_induction with
    | mem y hy => obtain ⟨j,rfl⟩ := hy; exact Algebra.subset_adjoin (mem_range_self (f := x) j)
    | algebraMap c => rw [AlgHom.commutes]; exact B.algebraMap_mem _
    | add _ _ _ _ hu hv => rw [map_add]; exact B.add_mem hu hv
    | mul _ _ _ _ hu hv => rw [map_mul]; exact B.mul_mem hu hv
  let i := (E.val.comp A.val).codRestrict B be
  have hi : Function.Injective i :=
    fun _ _ eq => Subtype.ext (E.val.injective (congrArg (fun x : B => x.val) eq))
  refine ⟨s,x,h.1.map (f := E.val) E.val.injective.injOn,eb,?_⟩
  intro z hz
  let w : E := ⟨z,hz⟩
  exact Independent.algebraic_map i.toRingHom E.val.toRingHom hi (fun _ => rfl)
    (h.isAlgebraic.isAlgebraic w)

private theorem sum_independent (E : IntermediateField K L)
    (x : I → L) (hx : AlgebraicIndependent K x)
    (h : Algebra.adjoin K (range x) ≤ E.toSubalgebra)
    {y : J → L} (hy : AlgebraicIndependent E y) :
    AlgebraicIndependent K (Sum.elim y x) := by
  let A := Algebra.adjoin K (range x)
  let i := Subalgebra.inclusion h
  let : Algebra A E := i.toRingHom.toAlgebra
  have : IsScalarTower A E L := .of_algebraMap_eq fun _ => rfl
  exact hx.sumElim (hy.restrictScalars (Subalgebra.inclusion_injective h))

variable [IsAlgClosed K]

private theorem disjoint (E : IntermediateField K L) (A : Subalgebra K L)
    (h : A ≤ E.toSubalgebra) {y : J → L} (hy : AlgebraicIndependent E y) :
    Function.Injective (Algebra.TensorProduct.lift (Independent.closure K y).val A.val
      (fun _ _ => Commute.all _ _)) := by
  obtain ⟨S,x,hx,he,hc⟩ := basis_covers E
  have hi := sum_independent E x hx he hy
  let i := Subalgebra.inclusion (h.trans hc)
  let f := Algebra.TensorProduct.map (AlgHom.id K (Independent.closure K y)) i
  have hf : Function.Injective f :=
    Module.Flat.lTensor_preserves_injective_linearMap i.toLinearMap
      (Subalgebra.inclusion_injective (h.trans hc))
  let j := Independent.evaluation y x (AlgEquiv.refl : L ≃ₐ[K] L)
  have hj : Function.Injective j := by
    have : NoZeroDivisors (Independent.closure K y ⊗[K] Independent.closure K x) :=
      Independent.noZeroDivisors
    refine Independent.embedding_of_coordinates _ (Independent.tensorCoords K y x) ?_
      (Independent.tensor_algebraic K y x)
    convert hi using 1
    funext t
    cases t <;> simp [j,Independent.tensorCoords,Independent.evaluation_tmul,Independent.coord]
  have eq : Algebra.TensorProduct.lift (Independent.closure K y).val A.val
      (fun _ _ => Commute.all _ _) = j.comp f := by
    apply AlgHom.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [f,j,Independent.evaluation_tmul,i]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  rw [eq]
  exact hj.comp hf


theorem specialize [Finite I] (x : I → L) {y : J → L}
    (hy : AlgebraicIndependent (IntermediateField.adjoin K (range x)) y) :
    ∃ (R : Subalgebra K L) (f : R →ₐ[K] L), range x ⊆ R ∧
      (∀ r : R, r.val ∈ range x → f r ∈ range (algebraMap K L)) ∧
      Independent.closure K y ≤ R ∧
      ∀ r : R, r.val ∈ Independent.closure K y → f r = r.val := by
  let A := Algebra.adjoin K (range x)
  let B := Independent.closure K y
  have h : A ≤ (IntermediateField.adjoin K (range x)).toSubalgebra :=
    Algebra.adjoin_le (IntermediateField.subset_adjoin K _)
  have : Algebra.FiniteType K A := Algebra.FiniteType.adjoin_of_finite (finite_range x)
  obtain ⟨φ,_⟩ := Independent.specialize_nonzero K (one_ne_zero (α := A))
  let j := Algebra.TensorProduct.lift B.val A.val (fun _ _ => Commute.all _ _)
  let k := Algebra.TensorProduct.lift B.val ((Algebra.ofId K L).comp φ)
    (fun _ _ => Commute.all _ _)
  let e := AlgEquiv.ofInjective j (disjoint _ _ h hy)
  let f := k.comp e.symm.toAlgHom
  have l (a : A) : (e ((1 : B) ⊗ₜ[K] a)).val = a.val := by
    simp [e,j]
  have r (b : B) : (e (b ⊗ₜ[K] (1 : A))).val = b.val := by
    simp [e,j]
  refine ⟨j.range,f,?_,?_,?_,?_⟩
  · intro z hz
    exact ⟨_,l ⟨z,Algebra.subset_adjoin hz⟩⟩
  · intro z hz
    let a : A := ⟨z.val,Algebra.subset_adjoin hz⟩
    have eq : z = e ((1 : B) ⊗ₜ[K] a) := Subtype.ext (l a).symm
    refine ⟨φ a,?_⟩
    rw [eq]
    simp [f,k]
  · intro z hz
    exact ⟨_,r ⟨z,hz⟩⟩
  · intro z hz
    let b : B := ⟨z.val,hz⟩
    have eq : z = e (b ⊗ₜ[K] (1 : A)) := Subtype.ext (r b).symm
    calc
      f z = k (b ⊗ₜ[K] (1 : A)) := by rw [eq]; simp [f]
      _ = z.val := by simp [k,b]

end ThreePlane.Exchange.Obstruction
