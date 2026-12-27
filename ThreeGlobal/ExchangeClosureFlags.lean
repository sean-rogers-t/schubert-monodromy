module

public import ThreeGlobal.ExchangeClosureTriple
public import ThreeGlobal.ExchangeClosureIndex
public import ThreeGlobal.ExchangeNumberFlags

/-!
# The exact ambiguity left by the labeled pair dimensions

The subgroup preserving the central pair dimensions is the 2-closure.
Its index over monodromy is read from any row of the same table.
The proof does not require the geometric triple-rank theorem.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Module ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge

variable {K ι : Type} [Field K] [CharZero K] [Fintype ι] {k n m : ℕ}
  {a : ι → Fin k → ℕ} (s : Shape a n m)

/-- Permutations preserving all intersection dimensions of pairs. -/
def pairRanks {D Ω : Type} [Field D] (V : Ω → Submodule D (Fin n → D)) :
    Subgroup (Perm Ω) where
  carrier := {σ | ∀ X Y,
    finrank D ↥(V (σ X) ⊓ V (σ Y)) = finrank D ↥(V X ⊓ V Y)}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {_ τ} h k x y => (h (τ x) (τ y)).trans (k x y)
  inv_mem' := by
    intro σ h x y
    have eq := h (σ.symm x) (σ.symm y)
    rw [σ.apply_symm_apply,σ.apply_symm_apply] at eq
    exact eq.symm

abbrev flagPlane (P : ↥(solutions (geometricCell K ι n) a m)) := P.val

abbrev incidentPlane
    (P : GeoPoints (schubertMap K n m a) (AlgebraicClosure (CellField K ι n))) :=
  underlying (universalRows K n a m) m P.val

include s in
theorem flag_pair_closure (K : Type) [Field K] [CharZero K] :
    pairClosure (geometricAction K n m a) = pairRanks flagPlane := by
  ext σ
  exact forall_congr' fun x => forall_congr' fun y =>
    (orbit_iff_center s x y (σ x) (σ y)).trans eq_comm

include s in
theorem incidence_pair_closure (K : Type) [Field K] [CharZero K] :
    pairClosure (incidenceAction K n m a) = pairRanks incidentPlane := by
  let e := fieldLifts (generic_rows K n m a) s.size
  have image : SameAction (incidenceAction K n m a) (geometricAction K n m a) e :=
    SameAction.of_equivariant (incidence_equivariant K a s.size)
  have eq (x) : (e x).val = incidentPlane x := fieldLifts_apply _ _ x
  ext σ
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  refine (PairOrbit.relabel image).trans ?_
  have test := orbit_iff_center s (e x) (e y) (e (σ x)) (e (σ y))
  rw [eq,eq,eq,eq] at test
  exact test.trans eq_comm

variable [IsAlgClosed K] (P : ↥(solutions (geometricCell K ι n) a m))
  {xs : List (ℕ × ℕ)}

/-- Read both indices directly from the ordered counts in the row at P.
All pair-table symmetries are actual geometric permutations exactly when
the returned list contains no balanced layer of subset size at least two. -/
theorem decoded_pair_index (h : decodeCounts (flagCounts s P) = some xs) :
    (geometricAction K n m a).range.relIndex (pairRanks flagPlane) = 2 ^ mirrorCount xs ∧
    (incidenceAction K n m a).range.relIndex (pairRanks incidentPlane) = 2 ^ mirrorCount xs ∧
    (pairRanks flagPlane = (geometricAction K n m a).range ↔
      ∀ k ∈ xs, ¬ mirrorLevel k.1 k.2) ∧
    (pairRanks incidentPlane = (incidenceAction K n m a).range ↔
      ∀ k ∈ xs, ¬ mirrorLevel k.1 k.2) := by
  have g := (decode_flags s P xs).mp h
  have i := (decode_incidence s P xs).mp h
  rw [← flag_pair_closure s,← incidence_pair_closure s]
  exact ⟨g.pair_index,i.pair_index,g.pair_closed_iff,i.pair_closed_iff⟩

end ThreePlane.Exchange.Wreath
