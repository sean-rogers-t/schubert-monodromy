module

public import ThreeGlobal.ExchangeTightNumeric

/-!
# From numerical pair distances to their ordinals

The numerical tables recover the full set of attained values once pairs
are visible. Their order then identifies each value with its ordinal,
even if the two actions have different degrees.
-/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

open Equiv

variable {G H Ω Ψ : Type} [Group G] [Group H] {π : G →* Perm Ω} {ρ : H →* Perm Ψ}
    {z : Ω → Ω → ℕ} {w : Ψ → Ψ → ℕ} {xs ys : List (ℕ × ℕ)} {L : ℕ}
    {d : Ω → Ω → ℤ} {d' : Ψ → Ψ → ℤ}

/-- Equality of the sets of attained numerical values, including the diagonal. -/
def SameLabels (d : Ω → Ω → ℤ) (d' : Ψ → Ψ → ℤ) : Prop :=
  ∀ r : ℤ, (∃ x y, d x y = r) ↔ ∃ u v, d' u v = r

theorem SameLabels.symm (s : SameLabels d d') : SameLabels d' d :=
  fun r => (s r).symm

theorem SameNumeric.symm (s : SameNumeric L d d') : SameNumeric L d' d :=
  fun t ht D => (s t ht D).symm

theorem SameNumeric.transfer (s : SameNumeric L d d') {t : ℕ} (ht : t ≤ L) (f : Fin t → Ω) :
    ∃ g : Fin t → Ψ, ∀ i j, d' (g i) (g j) = d (f i) (f j) :=
  (s t ht _).mp ⟨f,fun _ _ => rfl⟩

theorem SameNumeric.labels (s : SameNumeric L d d') (lo : 2 ≤ L) : SameLabels d d' := by
  intro r
  constructor
  · rintro ⟨x,y,rfl⟩
    obtain ⟨g,hg⟩ := s.transfer lo ![x,y]
    exact ⟨g 0,g 1,hg 0 1⟩
  rintro ⟨u,v,rfl⟩
  obtain ⟨f,hf⟩ := s.symm.transfer lo ![u,v]
  exact ⟨f 0,f 1,hf 0 1⟩

private theorem SameLabels.ordinal_le (s : SameLabels d d')
    (a : OrderedNumbers π xs d z) (b : OrderedNumbers ρ ys d' w)
    (x y u v) (eq : d x y = d' u v) : z x y ≤ w u v := by
  choose f g val using fun i j => (s (d i j)).mp ⟨i,j,rfl⟩
  have grow (i j p q) (lt : z i j < z p q) :
      w (f i j) (g i j) < w (f p q) (g p q) := by
    rwa [← b.2,val,val,a.2]
  exact (a.1.initial (w := fun i j => w (f i j) (g i j)) grow x y).trans_eq
    ((b.eq _ _ _ _).mp ((val x y).trans eq))

/-- The ordinal of a fixed numerical value is independent of the
choice of action and the pair attaining it. -/
theorem SameLabels.matching (s : SameLabels d d')
    (a : OrderedNumbers π xs d z) (b : OrderedNumbers ρ ys d' w) (x y u v) :
    d x y = d' u v ↔ z x y = w u v := by
  have forward (i j p q) (eq : d i j = d' p q) : z i j = w p q :=
    le_antisymm (s.ordinal_le a b i j p q eq) (s.symm.ordinal_le b a p q i j eq.symm)
  refine ⟨forward x y u v,fun h => ?_⟩
  obtain ⟨p,q,eq⟩ := (s _).mp ⟨x,y,rfl⟩
  exact eq.symm.trans ((b.eq p q u v).mpr ((forward x y p q eq.symm).symm.trans h))

theorem SameNumeric.support (s : SameNumeric L d d') (a : OrderedNumbers π xs d z)
    (b : OrderedNumbers ρ ys d' w) : SameSupport L z w := by
  by_cases small : L ≤ 1
  · exact tiny_support a.1 b.1 small
  have eq := (s.labels (by omega)).matching a b
  intro t ht D
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨g,hg⟩ := s.transfer ht f
    exact ⟨g,fun i j => ((eq _ _ _ _).mp (hg i j).symm).symm.trans (hf i j)⟩
  rintro ⟨g,hg⟩
  obtain ⟨f,hf⟩ := s.symm.transfer ht g
  exact ⟨f,fun i j => ((eq _ _ _ _).mp (hf i j)).trans (hg i j)⟩

theorem numeric_support_iff (a : OrderedNumbers π xs d z) (b : OrderedNumbers ρ ys d' w)
    (lo : 2 ≤ L) :
    SameNumeric L d d' ↔ SameLabels d d' ∧ SameSupport L z w := by
  refine ⟨fun s => ⟨s.labels lo,s.support a b⟩,?_⟩
  rintro ⟨labels,s⟩ t ht D
  have eq := labels.matching a b
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨g,hg⟩ := s.transfer ht f
    exact ⟨g,fun i j => ((eq _ _ _ _).mpr (hg i j).symm).symm.trans (hf i j)⟩
  rintro ⟨g,hg⟩
  obtain ⟨f,hf⟩ := s.symm.transfer ht g
  exact ⟨f,fun i j => ((eq _ _ _ _).mpr (hf i j)).trans (hg i j)⟩

end ThreePlane.Exchange.Wreath.Local
