module

public import ThreeGlobal.ExchangeRecoverCompose
public import ThreeGlobal.ExchangeRecoverAmbiguity
public import ThreeGlobal.ExchangeRecoverReduced

/-!
# Exactly what pair orbitals forget

Replace every (4,2) by the list (2,1),(3,1), inner first. Equality
of the resulting lists is necessary and sufficient for a bijection
preserving the raw ordered-pair orbit relation. Such a bijection
also identifies all invariant partitions.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters Realize

variable {G H Ω Ψ : Type} [Group G] [Group H] {π : G →* Perm Ω} {ρ : H →* Perm Ψ}
  {xs ys : List (ℕ × ℕ)}

def expandSix : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | a :: xs =>
    if a = (4,2) then (2,1) :: (3,1) :: expandSix xs else a :: expandSix xs

theorem expandSix_reduced (xs : List (ℕ × ℕ)) : (4,2) ∉ expandSix xs := by
  induction xs with
  | nil => simp [expandSix]
  | cons a xs ih =>
    by_cases h : a = (4,2)
    · simp [expandSix,h,ih]
    simp [expandSix,h,ih,Ne.symm h]

theorem Tower.expansion (a : Tower π xs) :
    ∃ (H Ψ : Type) (_ : Group H) (ρ : H →* Perm Ψ),
      Tower ρ (expandSix xs) ∧ ∃ f, PairData π ρ f := by
  induction a with
  | @point G Ω _ π one =>
    have eq : SameAction π π (Equiv.refl Ω) := .of_equivariant (fun _ _ => rfl)
    exact ⟨G,Ω,_,π,.point one,_,PairData.of_same eq⟩
  | @layer G Ω Q I Λ _ _ _ _ π q j e xs prev lo hi stage ih =>
    obtain ⟨H,Ψ,_,ρ,b,f,hf⟩ := ih
    have wrap := PairData.of_same (wrap_iff.mpr stage).same
    have t := tower_subset lo hi
    rw [expandSix]
    split
    · rename_i small
      obtain ⟨g,hg⟩ := t.same_of_eq Six.letters (congrArg (fun z => [z]) small)
      have inside := (PairData.of_same hg).trans Six.orbitals
      have data := hf.full_product inside t.full Six.pairs.full
      exact ⟨_,_,_,_,Six.pairs.append b,_,wrap.trans data⟩
    have eq : SameAction (subsetAction Λ j) (subsetAction Λ j) (Equiv.refl _) :=
      .of_equivariant (fun _ _ => rfl)
    have data := hf.full_product (PairData.of_same eq) t.full t.full
    exact ⟨_,_,_,_,t.append b,_,wrap.trans data⟩

/-- The complete ambiguity in reconstruction from the equivalence
relation on ordered pairs. The orbit classes are not ordered by
distance in this comparison. -/
theorem Tower.pairData_iff (a : Tower π xs) (b : Tower ρ ys) :
    (∃ f, PairData π ρ f) ↔ expandSix xs = expandSix ys := by
  obtain ⟨_,_,_,_,p,f,hf⟩ := a.expansion
  obtain ⟨_,_,_,_,q,g,hg⟩ := b.expansion
  constructor
  · rintro ⟨e,d⟩
    exact p.eq_of_reduced q ((hf.symm.trans d).trans hg)
      (expandSix_reduced _) (expandSix_reduced _)
  intro eq
  obtain ⟨e,h⟩ := p.same_of_eq q eq
  exact ⟨_,(hf.trans (PairData.of_same h)).trans hg.symm⟩

theorem Tower.pairPartitions_iff (a : Tower π xs) (b : Tower ρ ys) :
    (∃ f, PairData π ρ f ∧ (∀ S, Invariant π (S.comap f) ↔ Invariant ρ S)) ↔
      expandSix xs = expandSix ys := by
  rw [← a.pairData_iff b]
  exact ⟨fun ⟨f,h,_⟩ => ⟨f,h⟩,fun ⟨f,h⟩ => ⟨f,h,h.invariant_iff⟩⟩

end ThreePlane.Exchange.Wreath
