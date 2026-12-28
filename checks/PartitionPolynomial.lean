import ThreeGlobal.ExchangeSchubertEquation
import checks.PartitionConsumer

/-!
# A single equation for the generic solutions in explicit flag coordinates

The same finite code works for every field of constants of characteristic
zero. The equivalence uses exactly the automorphism acting on the vectors
of the plane. Both the plane set and the root set may be empty.
-/

noncomputable section
namespace OrdinarySchubert.Partitions

open ThreePlane ThreePlane.Frame ThreePlane.Compute

attribute [local instance] ThreePlane.Compute.strictDecidable

set_option maxHeartbeats 600000 in
/-- Use the independent strict lower entries of the labeled flag matrices
as coefficients, and all roots in the algebraic closure of their function
field. No degree, solution, or choice of a field automorphism is an input. -/
theorem polynomial (k m : ℕ) (l : List (List ℕ)) (h : Fits k m l) :
    ∃ q, Resolvent.fromPartitions k m l = .ok q ∧
      ∀ (K : Type) [Field K] [CharZero K],
        let f : Polynomial (F K (Fin l.length) (k+m)) :=
          Resolvent.interpret
            (fun t : ↥(strictIndices (Fin l.length) (k+m)) =>
              algebraMap (R K (Fin l.length) (k+m)) (F K (Fin l.length) (k+m))
              (MvPolynomial.X t))
            (Resolvent.over_integers K (cellVariables_independent K (Fin l.length) (k+m))) q
        f ≠ 0 ∧ f.natDegree = Nat.card (Points K k m l) ∧
        ∃ e : Points K k m l ≃ {z : E K (Fin l.length) (k+m) // Polynomial.aeval z f = 0},
          ∀ (σ : Aut K (Fin l.length) (k+m)) P P',
            σ (e P).val = (e P').val ↔ Moves σ P P' := by
  have v : ValidInput k m l := h
  have s := ((validInput_iff ..).mp v).2
  refine ⟨_, Resolvent.fromPartitions_ok v, ?_⟩
  intro K _ _
  have hs := Resolvent.overFlags_spec K s
  refine ⟨hs.1, hs.2.1.trans (point_count K k m l).symm, ?_⟩
  change ∃ e : ExplicitFlagAudit.PL m (rows k l)
      (ExplicitFlagAudit.columns K (Fin l.length) (k+m)) ≃
        ↥(Resolvent.zeros K (k+m) m (rows k l)),
    ∀ (σ : ExplicitFlagAudit.Gal K (Fin l.length) (k+m)) P P',
      σ (e P).val = (e P').val ↔ ExplicitFlagAudit.actsP σ P P'
  rw [ExplicitFlagAudit.columns_eq]
  let e := (Normal.tupleEquiv K s).symm.trans (Resolvent.rootEquiv K s)
  refine ⟨e, fun σ P P' => ?_⟩
  have action : (e (geometricAction K (k+m) m (rows k l) σ P)).val = σ (e P).val := by
    exact (congrArg (fun y => (Resolvent.rootEquiv K s y).val)
      (Normal.tupleEquiv_symm_action K s σ P)).trans
        (Resolvent.equivariant K s σ ((Normal.tupleEquiv K s).symm P))
  refine Iff.trans ?_ (ExplicitFlagAudit.vector_move K (k+m) m (rows k l) σ P P').symm
  exact ⟨fun eq => e.injective (Subtype.ext (action.trans eq)),
    fun eq => action.symm.trans (congrArg (fun x => (e x).val) eq)⟩

#print axioms polynomial

end OrdinarySchubert.Partitions
