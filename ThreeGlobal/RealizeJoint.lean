module

public import ThreeGlobal.RealizeFlags
public import Mathlib.FieldTheory.Galois.Infinite

/-!
# Joint surjectivity over the four-rectangle splitting field

After extending constants to an algebraically closed field, the only
field input concerns each induced flag system separately. No comparison
of the individual splitting fields or their branch divisors is needed.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open Equiv Wreath

variable {K F L P Ω I ι κ : Type} [Field K] [Field F] [Field L] [Algebra F L]
  [Group P] [Infinite K] [Fintype ι] [DecidableEq ι] [Fintype κ] {d : ℕ}
  [Algebra (ParameterRing K ι κ d) F] [IsFractionRing (ParameterRing K ι κ d) F]

theorem FactorsThrough.invariant {A M : ι → Submodule K (Vector K d)}
    {x : F} (h : FactorsThrough (induced (κ := κ) A M) x) :
    InvariantFraction κ A (fun i => A i ⊔ M i) x :=
  fun i v φ hz ha => Descends.line h (shear_nil i v φ hz) (induced_fixed hz ha)

def flagProjection (κ ι : Type) (A M : Submodule K (Vector K d)) :=
  induced (κ := κ) (fun _ : ι => A) (fun _ => M)

variable [CharZero L] [IsAlgClosed K] [Fintype I] [IsGalois F L]
  {f : I → (L ≃ₐ[F] L) →* P} {α : P →* Perm Ω}
  {G : Fin 4 → Submodule K (Vector K d)} {A : I → Submodule K (Vector K d)}
  {u : ℕ}

/-- In the four-rectangle construction it suffices to realize each
individual fiber group over its own system of induced flags. -/
theorem independent_of_flags (full : Full α) (faith : Function.Injective α)
    (onto : ∀ i, Function.Surjective (f i)) (small : Fintype.card κ < d)
    (pos : Position G) (out : ∀ i, Outside G u (A i)) (distinct : Function.Injective A)
    (model : ∀ i, Pullback (MonoidHom.id (L ≃ₐ[F] L)) (f i)
      (FactorsThrough (flagProjection κ ι (A i) (residual G)))) :
    Function.Surjective (tuple f) := by
  refine independent_of_pullbacks (ι := ι) (u := MonoidHom.id (L ≃ₐ[F] L)) (A := fun i _ => A i)
    (S := fun i _ => A i ⊔ residual G) full faith onto ?_ small ?_ ?_
  · exact fun z h => IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed z).mpr h)
  · exact fun i j ne _ => intervals_separated pos (out i) (out j) (distinct.ne ne)
  exact fun i => (model i).mono (fun _ h => FactorsThrough.invariant h)

end ThreePlane.Exchange.Realize
