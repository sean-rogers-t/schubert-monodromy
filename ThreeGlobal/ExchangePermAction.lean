module

public import ThreeGlobal.ExchangePermCover

/-!
# Reading the permutation group on the original solution set

The noncomplete graph forces the side bounds. Proper nonempty subsets
distinguish letter permutations, and an equivariant change of problem
transports the classification back to the original vertices.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Letters

open Equiv Finset Relation

variable {Ω Λ G Ψ : Type*} [Group G] {π : G →* Perm Ω} {ρ : G →* Perm Λ}
  {r : ℕ} {R : Ω → Ω → Prop} {A : Ω → Finset Λ}

/-- Any invariant undirected graph with a genuine edge is connected under
a primitive action. -/
theorem Primitive.connected (hp : Primitive π) (symm : ∀ {P Q}, R P Q → R Q P)
    (stable : ∀ (g : G) P Q, R P Q → R (π g P) (π g Q))
    (edge : ∃ P Q, P ≠ Q ∧ R P Q) : ∀ P Q, ReflTransGen R P Q := by
  have rev {P Q} (w : ReflTransGen R P Q) : ReflTransGen R Q P := by
    induction w with
    | refl => exact .refl
    | tail _ e ih => exact .head (symm e) ih
  let B : Setoid Ω := ⟨ReflTransGen R,⟨fun _ => .refl,rev,fun h k => h.trans k⟩⟩
  have inv (g : G) (P Q : Ω) (w : ReflTransGen R P Q) : ReflTransGen R (π g P) (π g Q) := by
    induction w with
    | refl => exact .refl
    | tail _ e ih => exact ih.tail (stable g _ _ e)
  rcases hp B inv with hi | ha
  · obtain ⟨P,Q,ne,e⟩ := edge
    exact (ne (hi P Q (ReflTransGen.single e))).elim
  exact ha

theorem adj_of_small {s t : Finset Λ} (ne : s ≠ t) (hc : s.card = t.card)
    (hs : s.card ≤ 1) : Adj s t := by
  have pos : 0 < s.card := by
    by_contra! zero
    exact ne ((card_eq_zero.mp (by omega)).trans (card_eq_zero.mp (by omega)).symm)
  obtain ⟨u,rfl⟩ := card_eq_one.mp (show s.card = 1 by omega)
  obtain ⟨v,rfl⟩ := card_eq_one.mp (show t.card = 1 by omega)
  refine ⟨u,mem_singleton_self _,v,fun h => ne ?_,fun x => ?_⟩
  · rw [mem_singleton.mp h]
  simp

theorem Labels.min_size (l : Labels π ρ R A r) (inj : Function.Injective A)
    (missing : ∃ P Q, P ≠ Q ∧ ¬R P Q) : 2 ≤ r := by
  obtain ⟨P,Q,ne,h⟩ := missing
  by_contra! small
  exact h ((l.lifts.adj_iff inj l.changes P Q).mpr
    (adj_of_small (inj.ne ne) ((l.size _).trans (l.size _).symm) (by rw [l.size]; omega)))

/-- The local exchange hypotheses, primitivity and a nonempty noncomplete
graph are sufficient. Both side bounds are conclusions. -/
theorem Labels.classify_noncomplete [Fintype Λ] (l : Labels π ρ R A r) (hp : Primitive π)
    (edge : ∃ P Q, R P Q) (missing : ∃ P Q, P ≠ Q ∧ ¬R P Q) :
    2 ≤ min r (Fintype.card Λ - r) ∧ 2 * min r (Fintype.card Λ - r) < Fintype.card Λ ∧
      FullSubsetAction π ρ R (min r (Fintype.card Λ - r)) := by
  classical
  obtain ⟨P,Q,e⟩ := edge
  have : Nonempty Ω := ⟨P⟩
  obtain ⟨u,hu,v,hv,_⟩ := l.changes P Q e
  have left := card_pos.mpr (show (A P).Nonempty from ⟨u,hu⟩)
  have right := card_pos.mpr (show (A P)ᶜ.Nonempty from ⟨v,mem_compl.mpr hv⟩)
  rw [l.size] at left
  rw [card_compl,l.size] at right
  have inj := l.tracks.injective hp l.lifts l.size left (by omega)
  have hr := l.min_size inj missing
  have hs := l.compl.min_size (by
    intro X Y he
    apply inj
    simpa using congrArg (fun s : Finset Λ => sᶜ) he) missing
  exact ⟨le_min hr hs,l.classify hp hr (by omega)⟩

/-- Proper nonempty r-subsets distinguish permutations of individual letters. -/
theorem subsetAction_injective [Fintype Λ] (hr : 1 ≤ r) (hn : r < Fintype.card Λ) :
    Function.Injective (subsetAction Λ r) := by
  classical
  intro p q he
  apply Perm.ext
  intro x
  by_contra ne
  let y := q.symm (p x)
  have xy : x ≠ y := fun e => ne ((q.apply_symm_apply (p x)).symm.trans (congrArg q e.symm))
  have sub : ({x} : Finset Λ) ⊆ univ.erase y :=
    singleton_subset_iff.mpr (mem_erase.mpr ⟨xy,mem_univ x⟩)
  obtain ⟨s,hs,sy,sz⟩ := exists_subsuperset_card_eq sub
    ((card_singleton x).le.trans hr) (by rw [card_erase_of_mem (mem_univ _), card_univ]; omega)
  let T : Subsets Λ r := ⟨s,sz⟩
  have hx : p x ∈ (subsetAction Λ r p T).val := (mem_subsetPerm p T (p x)).mpr
    (by rw [p.symm_apply_apply]; exact hs (mem_singleton_self x))
  rw [he] at hx
  have hy : y ∈ s := (mem_subsetPerm q T (p x)).mp hx
  exact (mem_erase.mp (sy hy)).1 rfl

/-- The original permutation action and the action on the letters have the
same kernel, even if the original acting group is an absolute Galois group. -/
theorem FullSubsetAction.same_kernel [Fintype Λ] (h : FullSubsetAction π ρ R r)
    (hr : 1 ≤ r) (hn : r < Fintype.card Λ) (g k : G) : π g = π k ↔ ρ g = ρ k := by
  obtain ⟨e,eq,_⟩ := h.2
  constructor
  · intro he
    apply subsetAction_injective hr hn
    apply Perm.ext
    intro T
    obtain ⟨P,rfl⟩ := e.surjective T
    rw [← eq,← eq,he]
  intro he
  apply Perm.ext
  intro P
  apply e.injective
  rw [eq,eq,he]

variable {τ : G →* Perm Ψ} {S : Ψ → Ψ → Prop}

theorem Primitive.transfer (hp : Primitive π) (e : Ω ≃ Ψ)
    (eq : ∀ (g : G) P, e (π g P) = τ g (e P)) : Primitive τ := by
  intro B stable
  let C : Setoid Ω := ⟨fun P Q => B.r (e P) (e Q),
    ⟨fun P => B.refl (e P),fun h => B.symm h,fun h k => B.trans h k⟩⟩
  have inv (g : G) (P Q : Ω) (h : B.r (e P) (e Q)) : B.r (e (π g P)) (e (π g Q)) := by
    rw [eq,eq]
    exact stable g _ _ h
  rcases hp C inv with hi | ha
  · left
    intro X Y
    obtain ⟨P,rfl⟩ := e.surjective X
    obtain ⟨Q,rfl⟩ := e.surjective Y
    exact fun h => congrArg e (hi P Q h)
  right
  intro X Y
  obtain ⟨P,rfl⟩ := e.surjective X
  obtain ⟨Q,rfl⟩ := e.surjective Y
  exact ha P Q

theorem FullSubsetAction.pullback (h : FullSubsetAction τ ρ S r) (e : Ω ≃ Ψ)
    (eq : ∀ (g : G) P, e (π g P) = τ g (e P))
    (adj : ∀ P Q, R P Q ↔ S (e P) (e Q)) : FullSubsetAction π ρ R r := by
  obtain ⟨hs,f,hf,ha⟩ := h
  exact ⟨hs,e.trans f,fun g P => (congrArg f (eq g P)).trans (hf g (e P)),
    fun P Q => (adj P Q).trans (ha (e P) (e Q))⟩

end ThreePlane.Exchange.Letters
