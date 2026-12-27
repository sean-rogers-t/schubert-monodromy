module

public import ThreeGlobal.BranchLabelRationalFree

/-!
# Fixed labels and projection from the full incidence parameters

Over an algebraically closed overfield in characteristic zero, invariance
under the stabilizer of any tuple is equivalent to rationality in that
tuple. On an independent incidence tuple the coordinates of a free lift
can then be forgotten for every relatively algebraic label.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Residual

open Branch MvPolynomial ThreePlane.Cover

variable {K L I J T : Type} [Field K] [Field L] [Algebra K L]

theorem scalar_of_fixed [CharZero K] [IsAlgClosed L] {z : L}
    (h : ∀ σ : L ≃ₐ[K] L, σ z = z) : z ∈ Set.range (algebraMap K L) := by
  have hz : IsAlgebraic K z := by
    by_contra ht
    have t : Transcendental K z := ht
    obtain ⟨σ,hσ⟩ := ThreePlane.Moving.move_transcendental t (t.pow (show 0 < 2 by decide))
    have e : z = 1 := by
      apply mul_left_cancel₀ t.ne_zero
      rw [← sq,← hσ,h,mul_one]
    exact t (by rw [e]; exact isAlgebraic_one)
  let A := algebraicClosure K L
  let a : A := ⟨z,mem_algebraicClosure_iff.mpr hz⟩
  suffices hh : a ∈ Set.range (algebraMap K A) by
    obtain ⟨u,hu⟩ := hh
    exact ⟨u,congrArg Subtype.val hu⟩
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) a).mpr
  intro τ
  let b : Unit → A := fun _ => a
  let f := A.val
  let g := A.val.comp τ.toAlgHom
  have e : (aeval (R := K) (f ∘ b)).ker = (aeval (R := K) (g ∘ b)).ker := by
    ext p
    change aeval (f ∘ b) p = 0 ↔ aeval (g ∘ b) p = 0
    rw [eval_comp,eval_comp,map_eq_zero_iff f f.injective,map_eq_zero_iff g g.injective]
  obtain ⟨σ,hσ⟩ := ThreePlane.Moving.move_tuple_of_ker e
  exact Subtype.ext ((hσ ()).symm.trans (h σ))

theorem mem_coord_of_fixed [CharZero K] [IsAlgClosed L] {x : I → L} {z : L}
    (h : ∀ σ : L ≃ₐ[K] L, (∀ i, σ (x i) = x i) → σ z = z) :
    z ∈ coordField K x := by
  let F := coordField K x
  obtain ⟨c,hc⟩ := scalar_of_fixed (K := F) (z := z) (fun σ =>
    h (σ.restrictScalars K) (fun i => σ.commutes (fieldEntries K x i)))
  exact hc ▸ c.property

theorem independent_second {x : I → L} {u : J → L}
    (h : AlgebraicIndependent K (Sum.elim x u)) :
    AlgebraicIndependent (coordField K x) u := by
  have a := h.comp (Equiv.sumComm J I) (Equiv.sumComm J I).injective
  rw [show Sum.elim x u ∘ Equiv.sumComm J I = Sum.elim u x from
    funext fun j => by cases j <;> rfl] at a
  exact IntermediateField.algebraicIndependent_adjoin_iff.mpr
    (AlgebraicIndependent.sumElim_iff.mp a).2

theorem rational_projection {x : I → L} {u : J → L} {base : T → L} {z : L}
    (h : AlgebraicIndependent K (Sum.elim x u)) (hb : ∀ i, base i ∈ coordField K x)
    (hz : z ∈ coordField K (Sum.elim x u)) (ha : IsAlgebraic (coordField K base) z) :
    z ∈ coordField K x := by
  refine rational_label hb (independent_second h) ?_ hz ha
  rintro (i | j)
  · exact (coordField (coordField K x) u).algebraMap_mem (fieldEntries K x i)
  exact IntermediateField.subset_adjoin _ _ ⟨j,rfl⟩

end ThreePlane.Exchange.Residual
