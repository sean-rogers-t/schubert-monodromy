module

public import ThreeGlobal.ExchangeRootSets

/-!
# Galois action on canonical frames

The canonical frame equations have coefficients in the flag field.
Applying a field automorphism to all entries preserves the equations,
and taking column space intertwines this action with the action on
solution planes. Any scalar encoding respecting the same automorphisms
therefore recovers both permutation images.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.Normal

open ThreePlane.Frame ThreePlane.Place ThreePlane.Bridge ThreePlane.Exchange
open PairSystem Equiv

variable {ι : Type} [Fintype ι] [Encodable ι] {k n m : ℕ} {a : ι → Fin k → ℕ}
variable (K : Type) [Field K]

/-- The canonical coordinates of a solution at the strict generic flag entries. -/
abbrev Tuple (n m : ℕ) (a : ι → Fin k → ℕ) :=
  {y : Coords n k → Generic K ι n //
    QF.Holds ((algebraMap (CellField K ι n) (Generic K ι n)) ∘ cellVariables K ι n)
      y (singleModel n m a)}

theorem tuple_holds (σ : Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n)
    (y : Tuple K n m a) :
    QF.Holds ((algebraMap (CellField K ι n) (Generic K ι n)) ∘ cellVariables K ι n)
      (σ ∘ y.val) (singleModel n m a) := by
  let x := (algebraMap (CellField K ι n) (Generic K ι n)) ∘ cellVariables K ι n
  have fix : σ.toRingEquiv.toRingHom ∘ x = x := funext fun i => σ.commutes (cellVariables K ι n i)
  have h := (Scalar.holds_hom σ.toRingEquiv.toRingHom x y.val (singleModel n m a)).mpr y.property
  rw [fix] at h
  exact h

/-- Entrywise action on the tuples, defined independently of any plane equivalence. -/
def tupleAction (n m : ℕ) (a : ι → Fin k → ℕ) :
    (Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n) →* Perm (Tuple K n m a) where
  toFun σ := {
    toFun y := ⟨σ ∘ y.val,tuple_holds K σ y⟩
    invFun y := ⟨σ.symm ∘ y.val,tuple_holds K σ.symm y⟩
    left_inv y := Subtype.ext (funext fun i => σ.symm_apply_apply (y.val i))
    right_inv y := Subtype.ext (funext fun i => σ.apply_symm_apply (y.val i))
  }
  map_one' := Perm.ext fun _ => Subtype.ext rfl
  map_mul' _ _ := Perm.ext fun _ => Subtype.ext rfl

theorem tupleAction_apply (n m : ℕ) (a : ι → Fin k → ℕ)
    (σ : Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n) (y : Tuple K n m a) :
    (tupleAction K n m a σ y).val = σ ∘ y.val := rfl

abbrev tupleEquiv (s : Shape a n m) :
    Tuple K n m a ≃ ↥(solutions (geometricCell K ι n) a m) :=
  singleModelEquiv s.size ((algebraMap (CellField K ι n) (Generic K ι n)) ∘
    cellVariables K ι n) a

theorem tupleEquiv_apply (s : Shape a n m) (y : Tuple K n m a) :
    (tupleEquiv K s y).val = cols (mat y.val) := rfl

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

theorem tupleEquiv_action (s : Shape a n m)
    (σ : Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n) (y : Tuple K n m a) :
    tupleEquiv K s (tupleAction K n m a σ y) = geometricAction K n m a σ (tupleEquiv K s y) := by
  apply Subtype.ext
  change cols (mat (σ ∘ y.val)) = conjugatePlane σ (cols (mat y.val))
  unfold conjugatePlane cols
  rw [Submodule.map_span,← Set.range_comp]
  rfl

theorem tupleEquiv_symm_action (s : Shape a n m)
    (σ : Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n)
    (P : ↥(solutions (geometricCell K ι n) a m)) :
    (tupleEquiv K s).symm (geometricAction K n m a σ P) =
      tupleAction K n m a σ ((tupleEquiv K s).symm P) :=
  Cover.equivariant_symm (tupleEquiv K s) (tupleEquiv_action K s) σ P

theorem same_tupleAction (s : Shape a n m) :
    SameAction (tupleAction K n m a) (geometricAction K n m a) (tupleEquiv K s) :=
  SameAction.of_equivariant (tupleEquiv_action K s)

variable {S : Set (Generic K ι n)}

/-- Permutations transported through the scalar bijection. -/
def scalarAction (n m : ℕ) (a : ι → Fin k → ℕ) {S : Set (Generic K ι n)}
    (e : Tuple K n m a ≃ ↥S) :
    (Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n) →* Perm ↥S :=
  e.permCongrHom.toMonoidHom.comp (tupleAction K n m a)

theorem scalarAction_apply (e : Tuple K n m a ≃ ↥S)
    (he : ∀ σ y, (e (tupleAction K n m a σ y)).val = σ (e y).val)
    (σ : Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n) (z : ↥S) :
    (scalarAction K n m a e σ z).val = σ z.val := by
  change (e (tupleAction K n m a σ (e.symm z))).val = _
  rw [he,e.apply_symm_apply]

theorem same_of_scalar (s : Shape a n m)
    (ρ : (Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n) →* Perm ↥S)
    (move : ∀ σ z, (ρ σ z).val = σ z.val)
    (e : Tuple K n m a ≃ ↥S)
    (he : ∀ σ y, (e (tupleAction K n m a σ y)).val = σ (e y).val) :
    SameAction (geometricAction K n m a) ρ ((tupleEquiv K s).symm.trans e) := by
  refine (same_tupleAction K s).symm.trans (SameAction.of_equivariant ?_)
  intro σ y
  exact Subtype.ext ((he σ y).trans (move σ (e y)).symm)

theorem same_incidence_of_scalar (s : Shape a n m)
    (ρ : (Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n) →* Perm ↥S)
    (move : ∀ σ z, (ρ σ z).val = σ z.val)
    (e : Tuple K n m a ≃ ↥S)
    (he : ∀ σ y, (e (tupleAction K n m a σ y)).val = σ (e y).val) :
    SameAction (incidenceAction K n m a) ρ
      ((fieldLifts (generic_rows K n m a) s.size).trans ((tupleEquiv K s).symm.trans e)) :=
  (SameAction.of_equivariant (incidence_equivariant K a s.size)).trans
    (same_of_scalar K s ρ move e he)

/-- The scalar permutations are exactly the field automorphisms restricted
to the scalar set. Their permutation image is the Schubert action. -/
theorem exists_scalarAction (s : Shape a n m) (e : Tuple K n m a ≃ ↥S)
    (he : ∀ σ y, (e (tupleAction K n m a σ y)).val = σ (e y).val) :
    ∃ ρ : (Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n) →* Perm ↥S,
      (∀ σ z, (ρ σ z).val = σ z.val) ∧
      SameAction (geometricAction K n m a) ρ ((tupleEquiv K s).symm.trans e) :=
  ⟨scalarAction K n m a e,scalarAction_apply K e he,
    same_of_scalar K s _ (scalarAction_apply K e he) e he⟩

end ThreePlane.Compute.Normal
