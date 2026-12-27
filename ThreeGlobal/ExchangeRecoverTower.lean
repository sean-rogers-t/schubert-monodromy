module

public import ThreeGlobal.ExchangeRecoverCounts
public import ThreeGlobal.ExchangeWreathCoordinate

/-!
# A uniquely indexed full tower

Levels are written from the innermost permutation action to the
outermost. Each is a pair (alphabet size, subset size).
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters

/-- A full tower with a specified list of levels. -/
inductive Tower : {G Ω : Type} → [Group G] → (G →* Perm Ω) → List (ℕ × ℕ) → Prop
  | point {G Ω : Type} [Group G] {π : G →* Perm Ω} (one : ∃ P : Ω, ∀ X, X = P) :
      Tower π []
  | layer {G Ω Q I Λ : Type} [Group G] [Group Q] [Fintype I] [Fintype Λ]
      {π : G →* Perm Ω} {q : Q →* Perm I} {j : ℕ} {e : Ω ≃ I × Subsets Λ j}
      {xs : List (ℕ × ℕ)}
      (previous : Tower q xs) (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ)
      (stage : Exact π q (subsetAction Λ j) e ⊥) :
      Tower π ((Fintype.card Λ,j) :: xs)

variable {G H Ω Ψ : Type} [Group G] [Group H] {π : G →* Perm Ω} {ρ : H →* Perm Ψ}
  {xs ys : List (ℕ × ℕ)}

theorem Tower.full (h : Tower π xs) : Full π := by
  induction h with
  | point one => exact .point one
  | layer _ lo hi stage ih => exact Full.layer ih lo hi stage

theorem Tower.chain (h : Tower π xs) : Chain π := h.full.chain

theorem Full.tower (h : Full π) : ∃ xs, Tower π xs := by
  induction h with
  | point one => exact ⟨_,.point one⟩
  | layer _ lo hi _ allowed stage ih =>
    obtain ⟨xs,a⟩ := ih
    rw [allowed rfl] at stage
    exact ⟨_,.layer a lo hi stage⟩

theorem Tower.transfer (h : Tower π xs) {f : Ω ≃ Ψ} (a : SameAction π ρ f) :
    Tower ρ xs := by
  cases h with
  | point one =>
    obtain ⟨P,hp⟩ := one
    refine .point ⟨f P,fun X => ?_⟩
    obtain ⟨X,rfl⟩ := f.surjective X
    exact congrArg f (hp X)
  | layer previous lo hi stage => exact .layer previous lo hi (stage.pullback a.symm)

theorem Tower.parameters (h : Tower π xs) :
    ∀ k ∈ xs, 1 ≤ k.2 ∧ 2*k.2 ≤ k.1 := by
  induction h with
  | point => simp
  | layer _ lo hi _ ih =>
    intro k hk
    rcases List.mem_cons.mp hk with rfl|h
    · exact ⟨lo,hi⟩
    exact ih _ h

theorem Tower.nil_of_point (h : Tower π xs) (one : ∃ P : Ω, ∀ X, X = P) : xs = [] := by
  cases h with
  | point => rfl
  | layer prev lo hi stage =>
    have := prev.full.nonempty
    obtain ⟨g,x,m,_⟩ := (stage.bottom prev.full.transitive lo hi).supported
    obtain ⟨P,hp⟩ := one
    exact (m ((hp _).trans (hp x).symm)).elim

/-- The permutation action determines the full list. First select
the least invariant partition admitting single-class support. The
local rank and degree recover one level. Recurse on the actual action
on classes, which is canonical up to relabeling. -/
theorem Tower.unique (a : Tower π xs) (b : Tower π ys) : xs = ys := by
  induction a generalizing ys with
  | point one => exact (b.nil_of_point one).symm
  | @layer G Ω Q I Λ _ _ _ _ π q j e xs prev lo hi stage ih =>
    have := prev.full.nonempty
    have := subset_nontrivial lo hi
    have bot := stage.bottom prev.full.transitive lo hi
    cases b with
    | point one => exact (Tower.layer prev lo hi stage).nil_of_point one
    | @layer _ _ H J Γ _ _ _ _ _ h k d ys before low high alt =>
      have := before.full.nonempty
      have := subset_nontrivial low high
      have other := alt.bottom before.full.transitive low high
      obtain ⟨_,x,_⟩ := bot.supported
      obtain ⟨ej,en⟩ := stage.recover_bottom prev.full.transitive lo hi other x
        (alt.pairRank_fibers before.full.transitive high) (classSize_fibers d x)
      obtain ⟨f,hf⟩ := equiv_of_fibers (bot.unique other)
      have same := same_base hf stage.transport.projects alt.transport.projects
      exact congr (congrArg List.cons (Prod.ext en.symm ej.symm)) (ih (before.transfer same.symm))

theorem Tower.unique_of_same (a : Tower π xs) (b : Tower ρ ys) {f : Ω ≃ Ψ}
    (s : SameAction π ρ f) : xs = ys := (a.transfer s).unique b

theorem full_iff_unique_tower : Full π ↔ ∃! xs, Tower π xs := by
  constructor
  · intro h
    obtain ⟨xs,a⟩ := h.tower
    exact ⟨xs,a,fun _ b => b.unique a⟩
  rintro ⟨_,h,_⟩
  exact h.full

end ThreePlane.Exchange.Wreath
