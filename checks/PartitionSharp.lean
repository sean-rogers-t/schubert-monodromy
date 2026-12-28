import ThreeGlobal.ExchangeWindowSharpFlags

namespace PartitionSharp

open ThreePlane.Exchange.Wreath ThreePlane.Exchange.Wreath.Local Equiv

variable {G H Ω Ψ : Type} [Group G] [Group H] {π : G →* Perm Ω} {ρ : H →* Perm Ψ}
    {z : Ω → Ω → ℕ} {w : Ψ → Ψ → ℕ} {xs ys : List (ℕ × ℕ)}

example (a : Numbering π xs z) (b : Numbering ρ ys w) {L : ℕ} (lo : 3 ≤ L) :
    (∀ t ≤ L, ∀ D : Fin t → Fin t → ℕ,
      (∃ f : Fin t → Ω, ∀ i j, z (f i) (f j) = D i j) ↔
      (∃ g : Fin t → Ψ, ∀ i j, w (g i) (g j) = D i j)) ↔
    xs.map (fun p => (min p.1 (L*p.2),p.2)) =
    ys.map (fun p => (min p.1 (L*p.2),p.2)) :=
  support_iff a b lo

example (a : Numbering π [(4,2)] z) (b : Numbering ρ [(2,1),(3,1)] w) :
    SameSupport 2 z w ∧ ¬ SameSupport 3 z w := by
  rw [support_two_iff a b,support_iff a b (by decide : 3 ≤ 3)]
  decide

example (a : Numbering π [(6,2)] z) (b : Numbering ρ [(7,2)] w) :
    SameSupport 3 z w ∧ ¬ SameSupport 4 z w := by
  rw [support_iff a b (by decide : 3 ≤ 3),support_iff a b (by decide : 3 ≤ 4)]
  decide

example (a : Numbering π [] z) (b : Numbering ρ [(2,1)] w) :
    SameSupport 1 z w ∧ ¬ SameSupport 2 z w :=
  ⟨tiny_support a b le_rfl,fun s => (by decide : offDiagonal [] ≠ offDiagonal [(2,1)])
    ((support_two_iff a b).mp s)⟩

#print axioms support_iff
#print axioms support_two_iff
#print axioms determines_iff
#print axioms geometric_alternative_iff
#print axioms Indistinguishable.lt_arity

end PartitionSharp
