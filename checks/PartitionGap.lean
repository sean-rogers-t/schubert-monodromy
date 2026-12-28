import ThreeGlobal.ExchangeTightGap

namespace PartitionGap

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge ThreePlane.Pair ThreePlane.Place
open ThreePlane.Exchange.Wreath ThreePlane.Exchange.Wreath.Local

variable {K ι : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ} {xs : List (ℕ × ℕ)}

example (s : Shape a n m) (h : Tower (geometricAction K n m a) xs)
    (tight : k = 2 * offDiagonal xs) :
    (∃ z, OrderedNumbers (geometricAction K n m a) xs (rankDistance flagPlane k) z ∧
      ∀ P Q, rankDistance flagPlane k P Q = 2 * (z P Q : ℤ)) ∧
    (∃ w, OrderedNumbers (incidenceAction K n m a) xs (rankDistance incidentPlane k) w ∧
      ∀ X Y, rankDistance incidentPlane k X Y = 2 * (w X Y : ℤ)) := by
  obtain ⟨P⟩ := h.full.nonempty
  obtain ⟨⟨z,f⟩,⟨w,i⟩⟩ := ordered_flag_numbers s P ((decode_flags s P xs).mpr h)
  exact ⟨⟨z,f,tight_flags s f tight⟩,⟨w,i,tight_incidence s i tight⟩⟩

#print axioms ThreePlane.Exchange.Wreath.Local.delta_bounds
#print axioms ThreePlane.Exchange.Wreath.Local.tight_delta
#print axioms ThreePlane.Exchange.Wreath.Local.tight_flags
#print axioms ThreePlane.Exchange.Wreath.Local.tight_incidence

end PartitionGap
