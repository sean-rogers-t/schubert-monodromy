module

public import ThreeGlobal.ExchangeAlgorithmSearch
public import ThreeGlobal.ExchangeRecoverSchubert
public import ThreeGlobal.ExchangeConstants

/-!
# Computing a monodromy tower by recursion on ranks alone

After the initial flag-to-packet passage there is no compression or change
of the ambient arrows. All recursive calls use subobjects, including
auxiliary ranks with nonmonotone quotient dimensions.
-/

@[expose] public section
namespace ThreePlane.Exchange.Algorithm

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Frame ThreePlane.Bridge
open ThreePlane.Cover ThreePlane.Duality Wreath

variable {ι : Type} [Fintype ι] [Encodable ι] [DecidableEq ι] {k m n : ℕ}
    {a : ι → Fin k → ℕ}

/-- Compute the degree and the inner-first tower. The second component
in degree zero is a placeholder. Use `tower` to distinguish zero and one. -/
def fromShape (s : Shape a n m) : ℕ × List (ℕ × ℕ) := classify (ranks (heights s) k)

def tower (s : Shape a n m) : Option (List (ℕ × ℕ)) :=
  let ans := fromShape s
  if ans.1 = 0 then none else some ans.2

theorem packet_degree (K : Type) [Field K] [CharZero K] (s : Shape a n m) :
    (fromShape s).1 = genericDegree K n m a := by
  obtain ⟨L,_,_,_,ar,hi,⟨u⟩⟩ := packet_bridge K s
  have q : Problem K ar (ranks (heights s) k) := ⟨hi,euler_shape s⟩
  exact (degree_eq q).trans (Nat.card_congr u.equiv.symm)

theorem fromShape_spec (K : Type) [Field K] [CharZero K] (s : Shape a n m)
    (pos : 0 < (fromShape s).1) :
    Tower (geometricAction K n m a) (fromShape s).2 ∧
    Tower (incidenceAction K n m a) (fromShape s).2 ∧
    (fromShape s).1 = (((fromShape s).2.map fun p => p.1.choose p.2).prod) := by
  obtain ⟨L,_,_,_,ar,hi,⟨u⟩⟩ := packet_bridge (AlgebraicClosure K) s
  have q : Problem (AlgebraicClosure K) ar (ranks (heights s) k) := ⟨hi,euler_shape s⟩
  obtain ⟨_,h,_⟩ := flag_constants K (AlgebraicClosure K) s
  have t := (((classify_packet q).2 pos).transfer u.same.symm).transfer h.symm
  exact ⟨t,(incidence_tower_iff K s).mpr t,(packet_degree K s).trans t.degree⟩

theorem tower_none (K : Type) [Field K] [CharZero K] (s : Shape a n m) :
    tower s = none ↔ genericDegree K n m a = 0 := by
  rw [← packet_degree K s]
  simp [tower]

theorem tower_geometric (K : Type) [Field K] [CharZero K] (s : Shape a n m)
    (xs : List (ℕ × ℕ)) :
    tower s = some xs ↔ Tower (geometricAction K n m a) xs := by
  dsimp only [tower]
  split
  · rename_i eq
    refine ⟨by simp,fun t => ?_⟩
    have pos : 0 < genericDegree K n m a :=
      Nat.card_pos_iff.mpr ⟨t.full.nonempty,(geometric_cell_finite K s).1⟩
    rw [← packet_degree K s,eq] at pos
    contradiction
  rename_i nz
  have h := (fromShape_spec K s (Nat.pos_of_ne_zero nz)).1
  rw [Option.some.injEq]
  exact ⟨fun e => e ▸ h,h.unique⟩

theorem tower_incidence (K : Type) [Field K] [CharZero K] (s : Shape a n m)
    (xs : List (ℕ × ℕ)) :
    tower s = some xs ↔ Tower (incidenceAction K n m a) xs := by
  rw [incidence_tower_iff K s,tower_geometric K s]

end ThreePlane.Exchange.Algorithm
