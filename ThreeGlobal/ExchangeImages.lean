module

public import ThreeGlobal.ExchangePermPrimitive

/-!
# Permutation isomorphisms and the precise subset-action conclusion

The two acting groups may be different. Every assertion compares their
actual permutation images and requires both inclusions.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Equiv Letters


variable {G H J Ω Ψ Φ : Type*} [Group G] [Group H] [Group J]
  {π : G →* Perm Ω} {ρ : H →* Perm Ψ} {η : J →* Perm Φ}
  {e : Ω ≃ Ψ} {f : Ψ ≃ Φ}

structure SameAction (π : G →* Perm Ω) (ρ : H →* Perm Ψ) (e : Ω ≃ Ψ) : Prop where
  forward : ∀ g, ∃ h, ∀ X, e (π g X) = ρ h (e X)
  backward : ∀ h, ∃ g, ∀ X, e (π g X) = ρ h (e X)

theorem SameAction.of_equivariant {σ : G →* Perm Ψ}
    (h : ∀ g X, e (π g X) = σ g (e X)) : SameAction π σ e :=
  ⟨fun g => ⟨g,h g⟩, fun g => ⟨g,h g⟩⟩

theorem SameAction.symm (h : SameAction π ρ e) : SameAction ρ π e.symm := by
  constructor
  · intro g
    obtain ⟨k,hk⟩ := h.backward g
    exact ⟨k, fun Y => by rw [e.symm_apply_eq, hk, e.apply_symm_apply]⟩
  · intro k
    obtain ⟨g,hg⟩ := h.forward k
    exact ⟨g, fun Y => by rw [e.symm_apply_eq, hg, e.apply_symm_apply]⟩

theorem SameAction.trans (h : SameAction π ρ e) (t : SameAction ρ η f) :
    SameAction π η (e.trans f) := by
  constructor
  · intro g
    obtain ⟨l,hl⟩ := h.forward g
    obtain ⟨j,hj⟩ := t.forward l
    exact ⟨j, fun X => by rw [trans_apply,hl,hj]; rfl⟩
  · intro j
    obtain ⟨l,hl⟩ := t.backward j
    obtain ⟨g,hg⟩ := h.backward l
    exact ⟨g, fun X => by rw [trans_apply,hg,hl]; rfl⟩

theorem SameAction.primitive (h : SameAction π ρ e) (p : Primitive π) : Primitive ρ := by
  intro B hB
  let A : Setoid Ω := ⟨fun X Y => B.r (e X) (e Y),
    ⟨fun _ => B.refl _, fun h => B.symm h, fun h g => B.trans h g⟩⟩
  have hs : ∀ g X Y, A.r X Y → A.r (π g X) (π g Y) := by
    intro g X Y hx
    obtain ⟨l,hl⟩ := h.forward g
    change B.r (e (π g X)) (e (π g Y))
    rw [hl,hl]
    exact hB l _ _ hx
  rcases p A hs with h1|h2
  · left
    intro U V huv
    obtain ⟨X,rfl⟩ := e.surjective U
    obtain ⟨Y,rfl⟩ := e.surjective V
    exact congrArg e (h1 X Y huv)
  · right
    intro U V
    obtain ⟨X,rfl⟩ := e.surjective U
    obtain ⟨Y,rfl⟩ := e.surjective V
    exact h2 X Y

/-- Full symmetric group on a finite alphabet, acting on subsets of
one fixed size. The middle size is allowed only for two letters. -/
def SubsetModel (π : G →* Perm Ω) : Prop :=
  ∃ Λ : Type, ∃ _ : Fintype Λ, ∃ j : ℕ,
    1 ≤ j ∧ 2*j ≤ Fintype.card Λ ∧ (1 < j → 2*j < Fintype.card Λ) ∧
    ∃ e : Ω ≃ Subsets Λ j, SameAction π (subsetAction Λ j) e

theorem SameAction.model (h : SameAction π ρ e) (m : SubsetModel ρ) : SubsetModel π := by
  obtain ⟨Λ,t,j,l,u,p,f,hf⟩ := m
  exact ⟨Λ,t,j,l,u,p,_,h.trans hf⟩

theorem model_of_full {Λ : Type} [Fintype Λ] {σ : G →* Perm Λ} {R : Ω → Ω → Prop}
    {j : ℕ} (l : 1 ≤ j) (u : 2*j < Fintype.card Λ)
    (t : FullSubsetAction π σ R j) : SubsetModel π := by
  obtain ⟨onto,e,h,_⟩ := t
  refine ⟨Λ,_,j,l,u.le,fun _ => u,e,⟨fun g => ⟨σ g,h g⟩,?_⟩⟩
  intro p
  obtain ⟨g,rfl⟩ := onto p
  exact ⟨g,h g⟩

theorem model_of_symmetric {Ω : Type} [Finite Ω] [Nontrivial Ω] {π : G →* Perm Ω}
    (s : Function.Surjective π) : SubsetModel π := by
  classical
  let := Fintype.ofFinite Ω
  let φ : Ω → Subsets Ω 1 := fun X => ⟨{X},Finset.card_singleton _⟩
  have bij : Function.Bijective φ := by
    constructor
    · intro X Y h
      exact Finset.singleton_inj.mp (congrArg Subtype.val h)
    · intro t
      obtain ⟨x,hx⟩ := Finset.card_eq_one.mp t.property
      exact ⟨x,Subtype.ext hx.symm⟩
  let e := Equiv.ofBijective φ bij
  have nat (g : G) (X : Ω) : e (π g X) = subsetAction Ω 1 (π g) (e X) := by
    apply Subtype.ext
    exact (Finset.map_singleton (π g).toEmbedding X).symm
  have l := Fintype.one_lt_card (α := Ω)
  refine ⟨Ω,_,1,by decide,by omega,by omega,e,⟨fun g => ⟨π g,nat g⟩,?_⟩⟩
  intro p
  obtain ⟨g,rfl⟩ := s p
  exact ⟨g,nat g⟩

end ThreePlane.Exchange
