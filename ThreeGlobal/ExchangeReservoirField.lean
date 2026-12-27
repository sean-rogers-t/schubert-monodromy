module

public import ThreeGlobal.RankObstructionField
public import ThreeGlobal.BranchGradientLinear

/-!
# A common test field

A countable supply of independent elements suffices to receive each
finite packet of coordinates separately. No relation is required
between the size of this field and the sizes of the fields from
which the packets came.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Branch.Reservoir

open Cardinal MvPolynomial ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Obstruction Block Incidence

variable {K L E ι J : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
    {n : ℕ} {a : ArmVertex ι n → ℕ}

theorem exists_family [Fintype ι] (K : Type) [Field K] (a : ArmVertex ι n → ℕ) :
    ∃ (E : Type) (_ : Field E) (_ : IsAlgClosed E) (_ : Algebra K E) (M : Family a E),
      ℵ₀ ≤ Algebra.trdeg K E ∧ AlgebraicIndependent K (values M) := by
  obtain ⟨E,f,c,_,i,_,big⟩ := Moving.exists_big K K
  obtain ⟨x,hx⟩ := fresh (Index a) big
  exact ⟨E,f,c,i,blockAt x,big,hx⟩

variable [IsAlgClosed E]

theorem embed_field [Finite J] (big : ℵ₀ ≤ Algebra.trdeg K E) (v : J → L) :
    Nonempty (IntermediateField.adjoin K (Set.range v) →ₐ[K] E) := by
  let F := IntermediateField.adjoin K (Set.range v)
  let _ := fieldEntries_algebraic K v
  obtain ⟨s,hs,b⟩ := exists_isTranscendenceBasis_subset (R := K) (Set.range (fieldEntries K v))
  let _ : Fintype s := ((Set.finite_range _).subset hs).fintype
  obtain ⟨y,hy⟩ := fresh s big
  let x : s → F := Subtype.val
  let T := Algebra.adjoin K (Set.range x)
  let e : T →ₐ[K] E := (aeval y).comp b.1.aevalEquiv.symm.toAlgHom
  have he : Function.Injective e :=
    (show Function.Injective (aeval (R := K) y) from hy).comp b.1.aevalEquiv.symm.injective
  let : Algebra T E := e.toRingHom.toAlgebra
  have : IsScalarTower K T E := .of_algHom e
  have : Module.IsTorsionFree T E := Module.isTorsionFree_iff_algebraMap_injective.mpr he
  have : Algebra.IsAlgebraic T F := b.isAlgebraic
  let f : F →ₐ[T] E := IsAlgClosed.lift
  exact ⟨f.restrictScalars K⟩

theorem match_family [Fintype ι] (i : L →ₐ[K] E) {H : Family a L} {M : Family a E}
    (h : AlgebraicIndependent K (values H)) (hi : AlgebraicIndependent K (values M)) :
    ∃ j : L →ₐ[K] E, (fun e => (H e).map j) = M := by
  obtain ⟨σ,hσ⟩ := Moving.move_tuple_of_ker
    ((algebraicIndependent_iff_ker_eq_bot.mp (h.map' i.injective)).trans
      (algebraicIndependent_iff_ker_eq_bot.mp hi).symm)
  exact ⟨σ.toAlgHom.comp i, funext fun e => Matrix.ext fun x y => hσ ⟨e,x,y⟩⟩

end ThreePlane.Exchange.Branch.Reservoir
