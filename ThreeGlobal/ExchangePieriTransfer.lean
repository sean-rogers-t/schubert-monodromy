module

public import ThreeGlobal.ExchangePieriRows

/-!
# Transferring a pair of points at independent frame entries

The triangular factorization argument from TileGeneric is repeated
for raw matrix entries. Both points are transported together. The
common rank, preserved upon descent, certifies distinctness.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.Pieri.Double

open Module ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge ThreePlane.Cover
open ThreePlane.Duality MvPolynomial

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K L] {n k m : ℕ}

private theorem map_mix [Algebra K E] (f : E →ₐ[K] L) (y : ι × Fin n × Fin n → E)
    (t : ι × Fin n × Fin n) : mixEntries (f ∘ y) t = f (mixEntries y t) := by
  simp [mixEntries, mix, lower, upper, apply_ite f]

variable [Fintype ι]

private theorem unmix {x : ι × Fin n × Fin n → L} (hi : AlgebraicIndependent K x) :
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
  refine ⟨f ∘ z,hz.map (f := f) f.injective.injOn,?_⟩
  funext t
  have he : mixEntries z t =
      hm.aevalEquivField (algebraMap (MvPolynomial (ι × Fin n × Fin n) K) _ (X t)) := by
    apply Subtype.ext
    rw [hm.aevalEquivField_algebraMap_apply_coe,aeval_X]
    exact (map_mix D.val z t).symm
  rw [map_mix,he]
  simp [f]

theorem many_of_independent [CharZero K] {x : ι × Fin n × Fin n → L}
    {a : ι → Fin k → ℕ} (s : Shape a n m) (hi : AlgebraicIndependent K x)
    (get : ∀ g : ι → Frame L (Fin n), (∀ i j r, g i j r = x (i,j,r)) →
      ∃ P Q, Solution g a m P ∧ Solution g a m Q ∧ P ≠ Q) :
    1 < genericDegree K n m a := by
  obtain ⟨y,hy,he⟩ := unmix hi
  have hd : ∀ i j, y (i,j,j) ≠ 0 := fun _ _ => hy.ne_zero _
  obtain ⟨P,Q,hP,hQ,pq⟩ := get (mixed y hd) (fun i j r => by
    rw [mixed_apply]
    exact congrFun he (i,j,r))
  let z := fun t : ↥(strictIndices ι n) => y t.val
  have hz : AlgebraicIndependent K z := hy.comp _ Subtype.val_injective
  have hc : cellFrame (cellOver L z) = cellFrame y := by
    apply cellFrame_congr
    intro t
    rw [cellOver_strict L z t,Algebra.algebraMap_self_apply]
  have hs (H) (h : Solution (mixed y hd) a m H) : Solution (cellFrame (cellOver L z)) a m H := by
    rw [hc,solution_change (cell_mixed_steps hd a m)]
    exact h
  let E := AlgebraicClosure L
  let f := IsScalarTower.toAlgHom K L E
  let v := f.toRingHom ∘ z
  have hv : AlgebraicIndependent K v := hz.map (f := f) f.injective.injOn
  let lift (H) (h : Solution (mixed y hd) a m H) : ↥(solutions (cellFrame (cellOver E v)) a m) :=
    ⟨_,solution_fieldImage f (cell_image f.toRingHom z) (hs H h)⟩
  obtain ⟨U,V,eq⟩ := descend_ordinary s hv (lift P hP) (lift Q hQ)
  have ne : U ≠ V := by
    intro e
    have r := (first_eq_iff U V).mpr e
    have ep : profile U V = ordinary (cellFrame (cellOver L z)) a m P Q :=
      eq.trans (ordinary_image f (cell_image f.toRingHom z) a m P Q)
    rw [ep] at r
    change finrank L ↥(P ⊓ Q) = k at r
    have p := Submodule.eq_of_le_of_finrank_eq inf_le_left (r.trans hP.1.symm)
    have q := Submodule.eq_of_le_of_finrank_eq inf_le_right (r.trans hQ.1.symm)
    exact pq (p.symm.trans q)
  have : Finite ↥(solutions (geometricCell K ι n) a m) := (geometric_cell_finite K s).1
  exact Finite.one_lt_card_iff_nontrivial.mpr ⟨⟨U,V,ne⟩⟩

end ThreePlane.Compute.Pieri.Double
