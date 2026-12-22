module

public import Schubert.SheetsNatural

@[expose] public section

/-!
# Comparing the framed and unframed Galois actions

The field L defines the inputs, while the larger field F defines a
generic frame. Algebraic closures can be embedded compatibly. Restricting
automorphisms on the larger closure to the smaller one transfers the
action on every solution and in particular preserves transitivity.
-/

noncomputable section
namespace Schubert.Sheets
open Intrinsic Global Descent FrameMap AlgebraicGeometry
open CategoryTheory hiding forget

universe u

variable {k L K F S E α β ι : Type u}
  [Field k] [Field L] [Field K] [Field F] [Field S] [Field E]
  [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
  [Algebra k F] [Algebra k S] [Algebra F S] [IsScalarTower k F S]
  {y : Target F α β (fun i => Fintype.card β - a i)} {z : SFrame S α β a}

namespace Cover

variable [Algebra L F] (C : Cover k y z)
  (B : Inputs L α β (Model.inputRanks α β a))
  (desc : mapInputs (algebraMap L F) B =
    inputPoints y (generic_frame_injective C.hk y C.independent))

include desc in
omit [IsScalarTower k F S] in
theorem finite_inputs [CharZero k] : FiniteGeometric B := by
  let D := Relative.problem α β a
  let x := (D.target ↧L).symm B
  let i := AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap L F))
  have fin := Relative.frame_in_open k C.hk C.hm C.cap C.total y
    (generic_frame_injective C.hk y C.independent) (Elimination.principal_independent C.independent)
  change (Relative.input k (a:=a) _ ≫ Relative.down k α β a)
    (IsLocalRing.closedPoint F) ∈ D.finiteLocus at fin
  rw [Relative.input_down,← desc] at fin
  have eq : i ≫ x = (D.target ↧F).symm (mapInputs (algebraMap L F) B) := by
    apply (D.target _).injective
    rw [D.target_nat,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    rfl
  rw [← D.finite_inputs_iff]
  change x (IsLocalRing.closedPoint L) ∈ D.finiteLocus
  rw [← eq] at fin
  exact (show i (IsLocalRing.closedPoint F) = IsLocalRing.closedPoint L from
    Subsingleton.elim (α:=PrimeSpectrum L) _ _) ▸ fin

variable [Algebra L K] [Algebra F E] [Algebra L E] [Algebra K E]
  [IsScalarTower L F E] [IsScalarTower L K E]

include desc in
omit [IsScalarTower k F S] in
theorem inputs_agree :
    underlying (mapInputs (algebraMap K E) (mapInputs (algebraMap L K) B)) =
      planes (mapTarget E y) := by
  rw [← mapInputs_comp,← IsScalarTower.algebraMap_eq,IsScalarTower.algebraMap_eq L F E,
    mapInputs_comp,desc]
  exact input_extension _ _

variable [Algebra k E] [IsScalarTower k F E]

include desc in
def compare [IsAlgClosed K] (fin : Finite (Global.Fiber (mapInputs (algebraMap L K) B))) :
    Over K B ≃ Fiber (a:=a) E y :=
  changeEquiv (Nat.add_pos_left C.hk _) _ fin (algebraMap K E) (C.inputs_agree B desc)

variable [IsAlgClosed K] (fin : Finite (Global.Fiber (mapInputs (algebraMap L K) B)))

omit [IsScalarTower k F S] [Algebra k E] [IsScalarTower k F E] in
theorem compare_plane (P : Over K B) :
    solutionPlane (C.compare (E:=E) B desc fin P) = mapPlane (algebraMap K E) (plane P) :=
  Module.Grassmannian.ext rfl

/-- Restriction of an automorphism preserves the actual permutation on
solutions. Surjectivity of restriction is not required. -/
theorem compare_action [Normal L K] (σ : E ≃ₐ[F] E) (P : Over K B) :
    C.compare B desc fin (unframedAction (Nat.add_pos_left C.hk _) B
      ((σ.restrictScalars L).restrictNormal K) P) =
    C.action σ (C.compare B desc fin P) := by
  apply plane_inj
  change solutionPlane _ = solutionPlane _
  rw [C.compare_plane,C.geometric_action,C.compare_plane,unframedAction_plane,
    ← mapPlane_comp,← mapPlane_comp]
  exact congrArg (fun φ => mapPlane φ (plane P))
    (RingHom.ext fun t => (σ.restrictScalars L).restrictNormal_commutes K t)

end Cover
end Schubert.Sheets
