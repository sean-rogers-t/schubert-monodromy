module

public import ThreeGlobal.ProfileTransfer
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

/-!
# From independent frames to the geometric generic flag cell

The lower and upper triangular coordinates are rational in the full
frame entries. An independent tuple therefore admits the factorization
over its own field, with independent strict lower entries. After passing
to the algebraic closure, descent of the finite fiber sends any solution
to the geometric generic cell.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Cover MvPolynomial

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K L] {n k m : ℕ}

private theorem map_mix [Algebra K E] (f : E →ₐ[K] L) (y : ι × Fin n × Fin n → E)
    (t : ι × Fin n × Fin n) : mixEntries (f ∘ y) t = f (mixEntries y t) := by
  simp [mixEntries, mix, lower, upper, apply_ite f]

variable [Fintype ι]

/-- Transport the triangular factorization from a generic product to the
given independent entries by identifying the two rational function fields. -/
private theorem unmix_independent {x : ι × Fin n × Fin n → L}
    (hi : AlgebraicIndependent K x) :
    ∃ y, AlgebraicIndependent K y ∧ mixEntries y = x := by
  have hd : ∀ i j, x (i,j,j) ≠ 0 := fun _ _ => hi.ne_zero _
  have hm : AlgebraicIndependent K (mixEntries x) := by
    apply entries_independent_of_full_trdeg
    rw [unmix_field K hd]
    exact entries_trdeg_lower_bound (x := x) id hi
  let D := IntermediateField.adjoin K (Set.range (mixEntries x))
  have hx (t) : x t ∈ D := by
    unfold D
    rw [unmix_field K hd]
    exact IntermediateField.subset_adjoin K _ (Set.mem_range_self t)
  let z : ι × Fin n × Fin n → D := fun t => ⟨x t,hx t⟩
  have hz : AlgebraicIndependent K z := AlgebraicIndependent.of_comp D.val hi
  let f : D →ₐ[K] L :=
    (IsFractionRing.liftAlgHom (algebraicIndependent_iff_injective_aeval.mp hi)).comp
      hm.aevalEquivField.symm.toAlgHom
  refine ⟨f ∘ z, hz.map (f := f) f.injective.injOn, ?_⟩
  funext t
  have he : mixEntries z t =
      hm.aevalEquivField (algebraMap (MvPolynomial (ι × Fin n × Fin n) K) _ (X t)) := by
    apply Subtype.ext
    rw [hm.aevalEquivField_algebraMap_apply_coe, aeval_X]
    exact (map_mix D.val z t).symm
  rw [map_mix, he]
  simp [f]

/-- A solution at independent full frames yields a solution over the
geometric generic flag field. The original solution field is arbitrary. -/
theorem geometric_of_independent_frames [CharZero K] {a : ι → Fin k → ℕ}
    {g : ι → Frame L (Fin n)} (s : Shape a n m) (hi : AlgebraicIndependent K (flagEntries g))
    (p : ∃ H, Solution g a m H) : ∃ P, Solution (geometricCell K ι n) a m P := by
  obtain ⟨H,hH⟩ := p
  obtain ⟨y,hy,he⟩ := unmix_independent hi
  have hd : ∀ i j, y (i,j,j) ≠ 0 := fun _ _ => hy.ne_zero _
  have hg : mixed y hd = g := by
    funext i
    refine DFunLike.ext _ _ fun j => funext fun r => ?_
    rw [mixed_apply]
    exact congrFun he (i,j,r)
  let x := fun t : ↥(strictIndices ι n) => y t.val
  have hx : AlgebraicIndependent K x := hy.comp _ Subtype.val_injective
  have hc : cellFrame (cellOver L x) = cellFrame y := by
    apply cellFrame_congr
    intro t
    rw [cellOver_strict L x t, Algebra.algebraMap_self_apply]
  have hs : Solution (cellFrame (cellOver L x)) a m H := by
    rw [hc, solution_change (cell_mixed_steps hd a m), hg]
    exact hH
  let E := AlgebraicClosure L
  let f := IsScalarTower.toAlgHom K L E
  let v := f.toRingHom ∘ x
  have hv : AlgebraicIndependent K v := hx.map (f := f) f.injective.injOn
  let Q : ↥(solutions (cellFrame (cellOver E v)) a m) :=
    ⟨_,solution_fieldImage f (cell_image f.toRingHom x) hs⟩
  obtain ⟨P,_,_⟩ := descend_ordinary s hv Q Q
  exact ⟨P.val,P.property⟩

end ThreePlane.Profile
