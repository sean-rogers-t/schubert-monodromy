import ThreeGlobal.ExchangePartitionMethods

/- Packet formulas also bypass the DNF expansion. -/
namespace PartitionReview
open ThreePlane ThreePlane.Compute ThreePlane.Compute.QF ThreePlane.Compute.QF.Compact
open ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Algorithm.Projection

variable {T J ι σ α : Type} {k m n : ℕ}

theorem negate_all {l : List α} {f : α → QF T σ}
    (h : ∀ i, Disjunction (negate (f i))) : Disjunction (negate (QF.all l f)) := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons i l ih => exact (h i).or ih

theorem match_recognized (A B : Mat n m (Term T σ)) : Recognized (same A B) :=
  Recognized.all fun _ _ => Recognized.all fun _ _ => ⟨([_],[]),rfl⟩

theorem different_recognized (A B : Mat n m (Term T σ)) :
    Disjunction (negate (same A B)) :=
  negate_all fun _ => negate_all fun _ => ⟨[_],rfl⟩

variable [Fintype ι] [Encodable ι] [Fintype J] [Encodable J]

theorem packet_compact (r : J → VectorZ ι n) (sub exclude : J → J → Bool) :
    Recognized (pattern r sub exclude) := by
  refine Recognized.and (Recognized.all fun _ _ => Recognized.all fun _ _ => ?_)
    (Recognized.and (Recognized.all fun _ _ => Recognized.all fun _ _ => ?_)
      (Recognized.all fun _ _ => Recognized.all fun _ _ => Recognized.and ?_ ?_))
  · exact (match_recognized _ _).and ⟨([_],[]),rfl⟩
  · exact match_recognized _ _
  · split
    · exact Recognized.all fun _ _ => match_recognized _ _
    exact ⟨([],[]),rfl⟩
  · split
    · exact Disjunction.recognized (negate_all fun _ => different_recognized _ _)
    exact ⟨([],[]),rfl⟩

theorem packet_size (r : J → VectorZ ι n) (sub exclude : J → J → Bool) :
    (pattern r sub exclude).compactSystems.length ≤ 1 :=
  (packet_compact ..).length_le_one

theorem actual_systems (r a : VectorZ ι n) (c : ℕ) :
    (many r c).compactSystems.length ≤ 1 ∧ (nested a r).compactSystems.length ≤ 1 ∧
    (common r a).compactSystems.length ≤ 1 :=
  ⟨packet_size ..,packet_size ..,packet_size ..⟩

#print axioms actual_systems
end PartitionReview
