module

public import ThreeGlobal.ExchangeCanonicalCompatible
public import ThreeGlobal.ExchangeBitsFlags

/-!
# Counting the actual subgroups consistent with the labeled pair dimensions
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Wreath

open Equiv Letters Finset
open scoped Classical

variable {G Q H Ω Ψ I J Λ : Type} [Group G] [Group Q] [Group H]
  {π : G →* Perm Ω} {ρ : H →* Perm Ψ} {q : Q →* Perm I}
  {z : Ω → Ω → ℕ} {w : I → I → ℕ} {xs : List (ℕ × ℕ)}
  {B C : Type} {j : ℕ} {e : Ω ≃ I × Subsets Λ j}

open Module

variable {E : Type} [Field E] {n : ℕ} (V : Ω → Submodule E (Fin n → E))

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge ThreePlane.Pair ThreePlane.Place

def rankDistance (k : ℕ) (X Y : Ω) : ℤ :=
  (k : ℤ) - finrank E ↥(V X ⊓ V Y)

variable {K ι : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι]
    {k m : ℕ} {a : ι → Fin k → ℕ} (s : Shape a n m)

theorem ordered_flag_numbers (P : ↥(solutions (geometricCell K ι n) a m))
    (key : decodeCounts (flagCounts s P) = some xs) :
    (∃ z, OrderedNumbers (geometricAction K n m a) xs (rankDistance flagPlane k) z) ∧
    (∃ w, OrderedNumbers (incidenceAction K n m a) xs (rankDistance incidentPlane k) w) := by
  obtain ⟨L,_,_,_,ar,hi,⟨u⟩⟩ := packet_bridge K s
  have q : Problem K ar (ranks (heights s) k) := ⟨hi,euler_shape s⟩
  obtain ⟨ys,z,nu,steps⟩ := q.numbering
    (Nat.card_pos_iff.mpr ⟨⟨u.equiv P⟩,q.finite⟩)
  obtain rfl := ((decode_flags s P xs).mp key).unique (nu.tower.transfer u.same.symm)
  have raw := nu.ordered dist₀_invariant steps
  have flag : OrderedNumbers (geometricAction K n m a) _ (rankDistance flagPlane k) _ :=
    raw.transport u.same.symm fun x y => (u.central x y).symm
  let e := fieldLifts (generic_rows K n m a) s.size
  have act : SameAction (incidenceAction K n m a) (geometricAction K n m a) e :=
    SameAction.of_equivariant (incidence_equivariant K a s.size)
  refine ⟨⟨_,flag⟩,⟨_,flag.transport act.symm ?_⟩⟩
  intro x y
  change _ = rankDistance flagPlane k (e x) (e y)
  have eq (t) : (e t).val = incidentPlane t := fieldLifts_apply _ _ _
  rw [rankDistance,rankDistance,flagPlane,flagPlane,eq x,eq y]

theorem decoded_subgroups (P : ↥(solutions (geometricCell K ι n) a m))
    (key : decodeCounts (flagCounts s P) = some xs) :
    let g := geometricAction K n m a
    let i := incidenceAction K n m a
    g.range.relIndex (Subgroup.normalizer g.range) = 2 ^ mirrorLayers xs ∧
    i.range.relIndex (Subgroup.normalizer i.range) = 2 ^ mirrorLayers xs ∧
    (compatible (rankDistance flagPlane k :
      ↥(solutions (geometricCell K ι n) a m) → _ → ℤ)).ncard =
        2 ^ (mirrorCount xs - mirrorLayers xs) ∧
    (compatible (rankDistance incidentPlane k :
      GeoPoints (schubertMap K n m a) (AlgebraicClosure (CellField K ι n)) → _ → ℤ)).ncard =
        2 ^ (mirrorCount xs - mirrorLayers xs) := by
  obtain ⟨⟨_,g⟩,⟨_,i⟩⟩ := ordered_flag_numbers s P key
  exact ⟨g.1.tower.symmetric_index,i.1.tower.symmetric_index,g.compatible_count,i.compatible_count⟩

end ThreePlane.Exchange.Wreath
