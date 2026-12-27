module

public import ThreeGlobal.ExchangeRecoverPairData

/-!
# Finding a first block from raw pair orbitals

Two different points of the same block are indistinguishable outside
that block when every external point sees them in the same pair orbit.
This condition is weaker than support and is intrinsic to the bare
equivalence relation on ordered pairs.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv

variable {G H Ω Ψ : Type} [Group G] [Group H] {π : G →* Perm Ω} {ρ : H →* Perm Ψ}
  {f : Ω ≃ Ψ} {R S : Setoid Ω} {T : Setoid Ψ}

/-- The witnessing permutation may depend on the external point. -/
def Twins (π : G →* Perm Ω) (R : Setoid Ω) : Prop :=
  ∃ x y, x ≠ y ∧ R.r x y ∧ ∀ z, ¬ R.r x z → PairOrbit π x z y z

theorem Supported.twins (s : Supported π R) : Twins π R := by
  obtain ⟨g,x,m,b⟩ := s
  refine ⟨x,π g x,m.symm,b _ ((π g).injective.ne m),fun z hz => ⟨g,rfl,?_⟩⟩
  exact Classical.byContradiction (fun ne => hz (b z ne))

theorem PairData.twins_iff (h : PairData π ρ f) (T : Setoid Ψ) :
    Twins π (T.comap f) ↔ Twins ρ T := by
  constructor
  · rintro ⟨x,y,ne,r,a⟩
    refine ⟨f x,f y,f.injective.ne ne,r,?_⟩
    intro z
    obtain ⟨z,rfl⟩ := f.surjective z
    exact fun hz => (h x z y z).mp (a z hz)
  rintro ⟨x,y,ne,r,a⟩
  obtain ⟨x,rfl⟩ := f.surjective x
  obtain ⟨y,rfl⟩ := f.surjective y
  exact ⟨x,y,fun e => ne (congrArg f e),r,fun z hz => (h x z y z).mpr (a _ hz)⟩

structure PairBottom (π : G →* Perm Ω) (R : Setoid Ω) : Prop where
  invariant : Invariant π R
  twins : Twins π R
  least : ∀ S, Invariant π S → Twins π S → R ≤ S

theorem PairBottom.unique (h : PairBottom π R) (k : PairBottom π S) : R = S :=
  le_antisymm (h.least _ k.invariant k.twins) (k.least _ h.invariant h.twins)

theorem PairData.bottom (h : PairData π ρ f) (b : PairBottom ρ T) :
    PairBottom π (T.comap f) := by
  refine ⟨h.pull b.invariant,(h.twins_iff _).mpr b.twins,?_⟩
  intro S inv sup
  let U := S.comap f.symm
  have e : U.comap f = S := by
    rw [show U = S.comap f.symm from rfl,← Setoid.comap_comp,
      f.symm_comp_self,Setoid.comap_id]
  have i : Invariant ρ U := (h.invariant_iff _).mp (e.symm ▸ inv)
  have s : Twins ρ U := (h.twins_iff _).mp (e.symm ▸ sup)
  rw [← e]
  exact fun _ _ r => b.least _ i s r

theorem PairData.pairRank (h : PairData π ρ f) (R : Setoid Ψ) :
    Wreath.pairRank π (R.comap f) = Wreath.pairRank ρ R := by
  let e : Inside (R.comap f) ≃ Inside R :=
    (f.prodCongr f).subtypeEquiv (fun _ => Iff.rfl)
  exact Nat.card_congr (Quotient.congr e (fun p q => h p.val.1 p.val.2 q.val.1 q.val.2))

theorem classSize_comap (f : Ω ≃ Ψ) (R : Setoid Ψ) (x : Ω) :
    classSize (R.comap f) x = classSize R (f x) :=
  Nat.card_congr (f.subtypeEquiv (fun _ => Iff.rfl))

end ThreePlane.Exchange.Wreath
