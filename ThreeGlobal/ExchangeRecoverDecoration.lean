module

public import ThreeGlobal.ExchangeRecoverPush
public import ThreeGlobal.ExchangeRecoverRead

/-!
# A support indicator on intervals of the partition lattice

For invariant S ≤ R the indicator asks whether the action on S-blocks
contains a nonidentity permutation supported within one R-block.
An indicator just on the original action would not detect ambiguities
above its first level.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv

variable {G H Ω Ψ : Type} [Group G] [Group H] {π : G →* Perm Ω} {ρ : H →* Perm Ψ}
  {f : Ω ≃ Ψ}

def SupportedModulo (π : G →* Perm Ω) (S R : Setoid Ω) : Prop :=
  ∃ (g : G) (x : Ω), ¬ S.r x (π g x) ∧ ∀ y, ¬ S.r y (π g y) → R.r x y

theorem supportedModulo_bot (π : G →* Perm Ω) (R : Setoid Ω) :
    SupportedModulo π ⊥ R ↔ Supported π R := by
  constructor
  · rintro ⟨g,x,m,s⟩
    exact ⟨g,x,Ne.symm m,fun y h => s y h.symm⟩
  rintro ⟨g,x,m,s⟩
  exact ⟨g,x,m.symm,fun y h => s y (Ne.symm h)⟩

theorem Projects.supportedModulo {p : Ω → Ψ} (pr : Projects π ρ p)
    (onto : Function.Surjective p) (S R : Setoid Ψ) :
    SupportedModulo π (S.comap p) (R.comap p) ↔ SupportedModulo ρ S R := by
  constructor
  · rintro ⟨g,x,m,s⟩
    obtain ⟨h,hg⟩ := pr.forward g
    refine ⟨h,p x,?_,?_⟩
    · rw [← hg]
      exact m
    intro z
    obtain ⟨y,rfl⟩ := onto z
    rw [← hg]
    exact s y
  rintro ⟨h,z,m,s⟩
  obtain ⟨g,hg⟩ := pr.backward h
  obtain ⟨x,rfl⟩ := onto z
  rw [← hg] at m
  exact ⟨g,x,m,fun y t => s (p y) (by rw [← hg]; exact t)⟩

structure PartitionData (π : G →* Perm Ω) (ρ : H →* Perm Ψ) (f : Ω ≃ Ψ) : Prop where
  pairs : PairData π ρ f
  indicator : ∀ S R, Invariant ρ S → Invariant ρ R → S ≤ R →
    (SupportedModulo π (S.comap f) (R.comap f) ↔ SupportedModulo ρ S R)

theorem PartitionData.of_same (h : SameAction π ρ f) : PartitionData π ρ f :=
  ⟨PairData.of_same h,fun _ _ _ _ _ =>
    (show Projects π ρ f from ⟨h.forward,h.backward⟩).supportedModulo f.surjective _ _⟩

theorem PartitionData.supported (h : PartitionData π ρ f) {R : Setoid Ψ}
    (inv : Invariant ρ R) : Supported π (R.comap f) ↔ Supported ρ R := by
  have bot : (⊥ : Setoid Ψ).comap f = ⊥ := Setoid.ext fun _ _ => f.injective.eq_iff
  have e := h.indicator ⊥ R (invariant_bot ρ) inv bot_le
  rwa [bot,supportedModulo_bot,supportedModulo_bot] at e

theorem PartitionData.bottom (h : PartitionData π ρ f) {R : Setoid Ψ}
    (b : Bottom ρ R) : Bottom π (R.comap f) := by
  refine ⟨h.pairs.pull b.invariant,(h.supported b.invariant).mpr b.supported,?_⟩
  intro S inv sup
  let T := S.comap f.symm
  have e : T.comap f = S := by
    rw [show T = S.comap f.symm from rfl,← Setoid.comap_comp,
      f.symm_comp_self,Setoid.comap_id]
  have i : Invariant ρ T := (h.pairs.invariant_iff _).mp (e.symm ▸ inv)
  have s : Supported ρ T := (h.supported i).mp (e.symm ▸ sup)
  rw [← e]
  exact fun _ _ r => b.least _ i s r

end ThreePlane.Exchange.Wreath
