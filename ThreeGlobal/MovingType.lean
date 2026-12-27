module

public import ThreeGlobal.MovingSync
public import ThreeGlobal.MovingDivisor
public import ThreeGlobal.OrbitBranch
public import ThreeGlobal.MovingPerm

/-!
# A generator of inertia on all sheets over a given divisor

If an inertia element acts nontrivially it induces every exchange
within each of its two-element orbits, at the same time.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Place

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Cover ThreePlane.Trait
open ThreePlane.Duality ThreePlane.Moving
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

section

variable {R S F E L X Y : Type} [CommRing R] [CommRing S] [Algebra R S]
  [Field E] [Field F] [Field L] [Algebra R L] [Algebra R F] [Algebra R E] [Algebra F E]
  [IsScalarTower R F E] [IsDomain R] [IsFractionRing R F] [IsDiscreteValuationRing R]
  [CharZero L] [IsAlgClosed L] [IsAlgClosure F E] [CharZero F] [IsDomain S] [Module.Finite R S]
  [Module.Free R S] [FaithfulSMul R S] [IsIntegrallyClosed S]

open scoped TensorProduct

private theorem sync_quotient {b m : ℕ}
    (f : (L ⊗[R] S) ≃ₐ[L] ((Fin b → DualNumber L) × (Fin m → L)))
    {ψ : integralClosure R E →ₐ[R] L} {σ : E ≃ₐ[F] E} (hσ : Inertial ψ σ)
    (ρ : (E ≃ₐ[F] E) →* Equiv.Perm X) (ne : ρ σ ≠ 1)
    (e : (S →ₐ[R] E) ≃ X) (d : (S →ₐ[R] L) ≃ Y)
    (he : ∀ τ u, e (genericAction R S F E τ u) = ρ τ (e u)) :
    ∃ q : X → Y, Function.Surjective q ∧ ∀ P Q, q P = q Q ↔ P = Q ∨ ρ σ P = Q := by
  have hn : genericAction R S F E σ ≠ 1 := by
    intro hh
    apply ne
    apply Equiv.Perm.ext
    intro P
    obtain ⟨u,rfl⟩ := e.surjective P
    exact (he σ u).symm.trans (congrArg e (Equiv.Perm.ext_iff.mp hh u))
  have onto' : Function.Surjective (reduce (S := S) ψ) := by
    intro u
    obtain ⟨v,hv⟩ := onto R S F E L ψ u
    exact ⟨(integralClosure R E).val.comp v, (reduce_lift ψ v).trans hv⟩
  refine ⟨d ∘ reduce ψ ∘ e.symm,d.surjective.comp (onto'.comp e.symm.surjective),?_⟩
  intro P Q
  obtain ⟨u,rfl⟩ := e.surjective P
  obtain ⟨v,rfl⟩ := e.surjective Q
  simp only [Function.comp_apply, e.symm_apply_apply, d.injective.eq_iff]
  refine (synchronized f hσ hn u v).trans (or_congr e.injective.eq_iff.symm ?_)
  exact e.injective.eq_iff.symm.trans (iff_of_eq (congrArg (· = e v) (he σ u)))

end

variable {K L ι : Type} [Field K] [CharZero K] [Field L] [IsAlgClosed L] [Algebra K L]
    [Fintype ι] {n k m : ℕ} {a : ι → Fin k → ℕ}
    (s : Shape a n m) (p : ∃ H, Solution (geometricCell K ι n) a m H)
    {x : ↥(strictIndices ι n) → L}

include s p

/-- The quotient by *one* nontrivial local permutation has the correct
special points. A reduction can be taken into any geometric residue
field above the specified center, up to relabelling the special points. -/
theorem inertia_quotient {σ : Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n}
    (hi : DivisorialAt (CellRing K ι n) (CellField K ι n) (Generic K ι n)
      (affine_prime (aeval (R := K) x).toRingHom) σ)
    (ne : geometricAction K n m a σ ≠ 1) :
    ∃ q : ↥(solutions (geometricCell K ι n) a m) → ↥(solutions (cellFrame (cellOver L x)) a m),
      Function.Surjective q ∧ ∀ P Q, q P = q Q ↔ P = Q ∨ geometricAction K n m a σ P = Q := by
  let b := affine_prime (aeval (R := K) x).toRingHom
  obtain ⟨ht,_,_,_,_,hE,Ω,_,_,_,_,_,ψ,hσ⟩ := hi
  obtain ⟨_, _, hL⟩ := affine_special (aeval (R := K) x).toRingHom
  obtain ⟨_,z,hz,hΩ⟩ := residue_coordinates b ht Ω
  obtain ⟨S,_,_,fin,free,dom,normal,⟨c⟩⟩ := normal_trait_all s p b ht
  obtain ⟨_,⟨f⟩⟩ := special_blocks s p hz hΩ c
  have : IsDiscreteValuationRing (Ring b) := affine_dvr b ht
  have inj : Function.Injective (algebraMap (CellRing K ι n) (Generic K ι n)) := by
    rw [IsScalarTower.algebraMap_eq (CellRing K ι n) (CellField K ι n) _]
    exact (algebraMap (CellField K ι n) _).injective.comp (IsFractionRing.injective _ _)
  have surj := projection_surjective inj s.size (generic_rows K n m a) p
  have faith := c.faithful
  have hg := generic_rows K n m a
  have hs := specRows (aeval (R := K) x).toRingHom (rowSpans_aeval x a m)
  rw [← hE] at hg
  rw [← hL] at hs
  let e := genericPlanes c hg s.size
  let copies := (closedCopies b S Ω).symm.trans (closedCopies b S L)
  let d := copies.trans (genericPlanes c hs s.size)
  have he := equivariant_of_natural (fixedEntries_geometricCell K ι n) e
    (genericPlanes_natural c hg s.size)
  exact sync_quotient f hσ (geometricAction K n m a) ne e d he

/-- The same element induces exactly d − r disjoint transpositions
on generic planes and on unmarked scheme lifts. -/
theorem inertia_pairs {σ : Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n}
    (hi : DivisorialAt (CellRing K ι n) (CellField K ι n) (Generic K ι n)
      (affine_prime (aeval (R := K) x).toRingHom) σ)
    (ne : geometricAction K n m a σ ≠ 1) :
    let loss := genericDegree K n m a - Nat.card ↥(solutions (cellFrame (cellOver L x)) a m)
    Pairs (geometricAction K n m a σ) loss ∧ Pairs (incidenceAction K n m a σ) loss := by
  have := (geometric_cell_finite K s).1
  obtain ⟨q,hq,he⟩ := inertia_quotient s p hi ne
  have h := pairs_of_quotient q hq (geometricAction K n m a σ) he
  let e := fieldLifts (generic_rows K n m a) s.size
  exact ⟨h,h.transfer e.symm (equivariant_symm e (incidence_equivariant K a s.size) σ)⟩

/-- This holds for every actual geometric flag divisor, including in
arbitrary higher rank with simultaneous double points. -/
theorem inertia_at_nonreduced (ht : (aeval (R := K) x).ker.height = 1)
    (hr : ¬ AlgebraicGeometry.IsReduced (specialFiber K m a x)) :
    let loss := genericDegree K n m a - Nat.card ↥(solutions (cellFrame (cellOver L x)) a m)
    ∃ σ, DivisorialAt (CellRing K ι n) (CellField K ι n) (Generic K ι n)
      (affine_prime (aeval (R := K) x).toRingHom) σ ∧ geometricAction K n m a σ ≠ 1 ∧
      Pairs (geometricAction K n m a σ) loss ∧ Pairs (incidenceAction K n m a σ) loss := by
  obtain ⟨σ,hσ,ne⟩ := (nonreduced_iff_inertia s p ht).mp hr
  exact ⟨σ,hσ,ne,inertia_pairs s p hσ ne⟩

/-- One geometric fiber with just one lost point suffices when the
action on ordered pairs of distinct solutions is transitive. -/
theorem symmetric_of_twice_of_one (tr : Twice (geometricAction K n m a))
    (ht : (aeval (R := K) x).ker.height = 1)
    (one : genericDegree K n m a = Nat.card ↥(solutions (cellFrame (cellOver L x)) a m) + 1) :
    Function.Surjective (geometricAction K n m a) ∧
      Function.Surjective (incidenceAction K n m a) := by
  have := (geometric_cell_finite K s).1
  have hd := (nonreduced_iff_drop_all s p ht).mpr
    (lt_of_lt_of_eq (Nat.lt_succ_self _) one.symm)
  obtain ⟨σ,_,_,hs,_⟩ := inertia_at_nonreduced s p ht hd
  rw [one, Nat.add_sub_cancel_left] at hs
  have all := ThreePlane.Cover.symmetric (geometricAction K n m a) tr ⟨σ,hs.one_witness⟩
  let e := fieldLifts (generic_rows K n m a) s.size
  exact ⟨all, surjective_of_equivariant e.symm
    (equivariant_symm e (incidence_equivariant K a s.size)) all⟩

end ThreePlane.Place
