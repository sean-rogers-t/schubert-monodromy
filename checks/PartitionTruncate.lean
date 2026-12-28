import ThreeGlobal.ExchangeTruncateFlags

namespace PartitionTruncate

open ThreePlane.Exchange.Wreath ThreePlane.Exchange.Wreath.Local Equiv

-- Direct caller with the requested hypotheses.
example {G H Ω Ψ : Type} [Group G] [Group H] {π : G →* Perm Ω} {π' : H →* Perm Ψ}
    {z : Ω → Ω → ℕ} {w : Ψ → Ψ → ℕ} {xs ys : List (ℕ × ℕ)}
    (a : Numbering π xs z) (a' : Numbering π' ys w) {t L : ℕ}
    (h : xs.map (fun p => (min p.1 (L*p.2),p.2)) =
         ys.map (fun p => (min p.1 (L*p.2),p.2))) (le : t ≤ L) (f : Fin t → Ω) :
    ∃ g : Fin t → Ψ, ∀ i j, z (f i) (f j) = w (g i) (g j) :=
  lift_tuple a a' (L := L) h le f

example {G H Ω Ψ : Type} [Group G] [Group H] {π : G →* Perm Ω} {ρ : H →* Perm Ψ}
    {z : Ω → Ω → ℕ} {w : Ψ → Ψ → ℕ}
    (a : Numbering π [(4,2),(2,1)] z) (b : Numbering ρ [(5,2),(3,1)] w)
    (f : Fin 0 → Ω) :
    ∃ g : Fin 0 → Ψ, ∀ i j, z (f i) (f j) = w (g i) (g j) :=
  lift_tuple a b (L := 0) rfl le_rfl f

#guard neededArity [] == 0
#guard neededArity [(4,2),(2,1)] == 3
#guard neededArity [(8,2),(2,1)] == 5
#guard truncate 4 [(8,2),(2,1)] == truncate 4 [(9,2),(2,1)]
#guard truncate 5 [(8,2),(2,1)] != truncate 5 [(9,2),(2,1)]
#guard truncate 3 [(6,2),(2,1)] == truncate 3 [(7,2),(2,1)]
#guard truncate 3 [(4,2),(2,1)] != truncate 3 [(5,2),(2,1)]

#print axioms lift_tuple
#print axioms tuple_iff_of_truncate
#print axioms truncate_alternative
#print axioms truncate_unique_iff
#print axioms geometric_alternative

end PartitionTruncate
