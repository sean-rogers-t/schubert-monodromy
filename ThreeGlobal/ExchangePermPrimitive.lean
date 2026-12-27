module

public import ThreeGlobal.ExchangePermJohnson

/-!
# Primitive actions with independent label exchanges

The hypotheses are local at each solution. The exchange property gives
surjectivity onto all subsets of the specified size. Primitivity makes this
an identification, so the local stabilizers now apply to every subset.
The two sides can be interchanged before applying the group argument.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Letters

open Equiv Finset

variable {G Ω Λ : Type*} [Group G] {π : G →* Perm Ω} {ρ : G →* Perm Λ}
  {r : ℕ} {R : Ω → Ω → Prop} {A : Ω → Finset Λ}

/-- The invariant-partition condition in the same form as the test on
Schubert solutions. No faithfulness of the acting group is assumed. -/
def Primitive (π : G →* Perm Ω) : Prop :=
  ∀ B : Setoid Ω, (∀ (g : G) (P Q : Ω), B.r P Q → B.r (π g P) (π g Q)) →
    (∀ P Q, B.r P Q → P = Q) ∨ (∀ P Q, B.r P Q)

/-- A nonconstant equivariant invariant of a primitive action separates points. -/
theorem Primitive.separates {T : Sort*} (hp : Primitive π) (f : Ω → T)
    (stable : ∀ (g : G) (P Q : Ω), f P = f Q → f (π g P) = f (π g Q))
    (moves : ∃ P Q, f P ≠ f Q) : Function.Injective f := by
  let B : Setoid Ω := ⟨fun P Q => f P = f Q,
    ⟨fun _ => rfl,fun h => h.symm,fun h k => h.trans k⟩⟩
  rcases hp B stable with hi | ha
  · exact fun {_ _} => hi _ _
  obtain ⟨P,Q,h⟩ := moves
  exact (h (ha P Q)).elim

/-- An arbitrary action on labels tracks membership in the subset at a solution. -/
def Tracks (π : G →* Perm Ω) (ρ : G →* Perm Λ) (A : Ω → Finset Λ) : Prop :=
  ∀ (g : G) (P : Ω) (u : Λ), ρ g u ∈ A (π g P) ↔ u ∈ A P

theorem Tracks.map (h : Tracks π ρ A) (g : G) (P : Ω) :
    A (π g P) = (A P).map (ρ g).toEmbedding := by
  apply Finset.ext
  intro x
  rw [mem_map_equiv]
  simpa only [Equiv.apply_symm_apply] using h g P ((ρ g).symm x)

theorem Tracks.injective [Nonempty Ω] [Fintype Λ] (h : Tracks π ρ A) (hp : Primitive π)
    (he : Lifts R A) (size : ∀ P, (A P).card = r)
    (hr : 1 ≤ r) (hn : r < Fintype.card Λ) : Function.Injective A := by
  classical
  refine hp.separates A (fun g P Q e => by rw [h.map,h.map,e]) ?_
  obtain ⟨P⟩ := (inferInstance : Nonempty Ω)
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (A P).card by rw [size]; exact hr)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (A P)ᶜ.card by rw [card_compl,size]; omega)
  obtain ⟨Q,_,w⟩ := he P u hu v (mem_compl.mp hv)
  refine ⟨P,Q,fun eq => mem_compl.mp hv ?_⟩
  rw [eq]
  exact (w v).mpr (.inl rfl)

/-- At the middle level a subset and its complement give the same partition
of the letters into sides. Exchanging one of two letters on the same side
changes this partition, so primitivity forbids that level. -/
theorem Tracks.not_middle [Nonempty Ω] [Fintype Λ] (h : Tracks π ρ A) (hp : Primitive π)
    (he : Lifts R A) (size : ∀ P, (A P).card = r) (hr : 2 ≤ r) :
    2 * r ≠ Fintype.card Λ := by
  classical
  intro hn
  obtain ⟨P⟩ := (inferInstance : Nonempty Ω)
  obtain ⟨u,hu,w,hw,uw⟩ := one_lt_card.mp (show 1 < (A P).card by rw [size]; exact hr)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (A P)ᶜ.card by rw [card_compl,size]; omega)
  have uv : u ≠ v := fun e => mem_compl.mp hv (e ▸ hu)
  let side (T : Ω) (x y : Λ) := (x ∈ A T ↔ y ∈ A T)
  have inj : Function.Injective side := by
    apply hp.separates
    · intro g S T eq
      funext x y
      obtain ⟨x,rfl⟩ := (ρ g).surjective x
      obtain ⟨y,rfl⟩ := (ρ g).surjective y
      unfold side
      rw [h g S,h g S,h g T,h g T]
      exact congrFun (congrFun eq x) y
    obtain ⟨Q,_,m⟩ := he P u hu v (mem_compl.mp hv)
    refine ⟨P,Q,fun eq => ?_⟩
    have sw : side Q u w := eq ▸ (show side P u w from iff_of_true hu hw)
    have uq := sw.mpr ((m w).mpr (.inr ⟨uw.symm,hw⟩))
    exact (m u).mp uq |>.elim uv (fun e => e.1 rfl)
  obtain ⟨Q,hq⟩ := he.onto size (A P)ᶜ (by rw [card_compl,size]; omega)
  have eq : side Q = side P := by
    funext x y
    unfold side
    rw [hq,mem_compl,mem_compl]
    exact propext not_iff_not
  have uq : u ∈ A Q := (inj eq).symm ▸ hu
  exact mem_compl.mp (hq ▸ uq) hu

/-- Local facts furnished by an exchange rectangle at each vertex.
The stabilizer is transitive on each side and its two actions can be
chosen independently. The cardinality refers to the selected side. -/
structure Labels (π : G →* Perm Ω) (ρ : G →* Perm Λ)
    (R : Ω → Ω → Prop) (A : Ω → Finset Λ) (r : ℕ) : Prop where
  size : ∀ P, (A P).card = r
  tracks : Tracks π ρ A
  lifts : Lifts R A
  changes : ∀ P Q, R P Q → Adj (A P) (A Q)
  transitive : ∀ P u v, (u ∈ A P ↔ v ∈ A P) → ∃ g, π g P = P ∧ ρ g u = v
  independent : ∀ P g h, π g P = P → π h P = P →
    ∃ k, (∀ u ∈ A P, ρ k u = ρ g u) ∧ (∀ u ∉ A P, ρ k u = ρ h u)

theorem Labels.compl [DecidableEq Λ] [Fintype Λ] (l : Labels π ρ R A r) :
    Labels π ρ R (fun P => (A P)ᶜ) (Fintype.card Λ - r) where
  size P := by rw [card_compl,l.size]
  tracks g P x := by rw [mem_compl,mem_compl,l.tracks g P x]
  lifts := l.lifts.compl
  changes P Q e := by
    obtain ⟨u,hu,v,hv,w⟩ := l.changes P Q e
    exact ⟨v,mem_compl.mpr hv,u,by simpa using hu,w.compl hu hv⟩
  transitive P u v h := by
    rw [mem_compl,mem_compl,not_iff_not] at h
    exact l.transitive P u v h
  independent P g h hg hh := by
    obtain ⟨k,kin,kout⟩ := l.independent P h g hh hg
    exact ⟨k,fun x hx => kout x (mem_compl.mp hx),fun x hx => kin x (by simpa using hx)⟩

theorem Labels.supported [Nonempty Ω] (l : Labels π ρ R A r) : SupportedTransitive ρ r := by
  intro s hs u hu v hv
  obtain ⟨P,rfl⟩ := l.lifts.onto l.size s hs
  obtain ⟨g,hg,hgu⟩ := l.transitive P u v (iff_of_true hu hv)
  obtain ⟨k,kin,kout⟩ := l.independent P g 1 hg (by rw [map_one]; rfl)
  refine ⟨k,(kin u hu).trans hgu,fun x hx => ?_⟩
  rw [kout x hx,map_one]
  rfl

theorem Labels.projects [Nonempty Ω] (l : Labels π ρ R A r)
    (inj : Function.Injective A) : Independent ρ r := by
  intro s hs g hg
  obtain ⟨P,rfl⟩ := l.lifts.onto l.size s hs
  have gp : π g P = P := by
    apply inj
    apply Finset.ext
    intro x
    obtain ⟨u,rfl⟩ := (ρ g).surjective x
    exact (l.tracks g P u).trans (hg u).symm
  obtain ⟨k,kin,kout⟩ := l.independent P g 1 gp (by rw [map_one]; rfl)
  refine ⟨k,kin,fun x hx => ?_⟩
  rw [kout x hx,map_one]
  rfl

/-- All permutations of the letters occur. A single identification of the
vertices with r-subsets intertwines the actions and the graph relations. -/
def FullSubsetAction (π : G →* Perm Ω) (ρ : G →* Perm Λ) (R : Ω → Ω → Prop) (r : ℕ) : Prop :=
  Function.Surjective ρ ∧ ∃ e : Ω ≃ Subsets Λ r,
    (∀ g P, e (π g P) = subsetAction Λ r (ρ g) (e P)) ∧
    (∀ P Q, R P Q ↔ Adj (e P).val (e Q).val)

theorem Labels.classify_of_injective [Nonempty Ω] [Fintype Λ] (l : Labels π ρ R A r)
    (inj : Function.Injective A) (hr : 2 ≤ r) (hn : 2 * r ≤ Fintype.card Λ) :
    FullSubsetAction π ρ R r := by
  let f (P : Ω) : Subsets Λ r := ⟨A P,l.size P⟩
  have bij : Function.Bijective f := by
    refine ⟨fun {_ _} h => inj (congrArg Subtype.val h),fun s => ?_⟩
    obtain ⟨P,h⟩ := l.lifts.onto l.size s.val s.prop
    exact ⟨P,Subtype.ext h⟩
  exact ⟨symmetric_of_stabilizers l.supported (l.projects inj) hr hn,
    Equiv.ofBijective f bij,fun g P => Subtype.ext (l.tracks.map g P),
    l.lifts.adj_iff inj l.changes⟩

theorem Labels.classify_small_side [Nonempty Ω] [Fintype Λ] (l : Labels π ρ R A r)
    (hp : Primitive π) (hr : 2 ≤ r) (hn : 2 * r ≤ Fintype.card Λ) :
    2 * r < Fintype.card Λ ∧ FullSubsetAction π ρ R r := by
  have strict := lt_of_le_of_ne hn (l.tracks.not_middle hp l.lifts l.size hr)
  have inj := l.tracks.injective hp l.lifts l.size (by omega) (by omega)
  exact ⟨strict,l.classify_of_injective inj hr hn⟩

/-- The noncomplete primitive case, allowing either side to be the smaller one. -/
theorem Labels.classify [Nonempty Ω] [Fintype Λ] (l : Labels π ρ R A r)
    (hp : Primitive π) (hr : 2 ≤ r) (hs : r + 2 ≤ Fintype.card Λ) :
    2 * min r (Fintype.card Λ - r) < Fintype.card Λ ∧
      FullSubsetAction π ρ R (min r (Fintype.card Λ - r)) := by
  classical
  by_cases h : r ≤ Fintype.card Λ - r
  · rw [min_eq_left h]
    exact l.classify_small_side hp hr (by omega)
  rw [min_eq_right (by omega)]
  exact l.compl.classify_small_side hp (by omega) (by omega)

theorem FullSubsetAction.card [Fintype Ω] [Fintype Λ] (h : FullSubsetAction π ρ R r) :
    Fintype.card Ω = (Fintype.card Λ).choose r := by
  obtain ⟨e,_⟩ := h.2
  exact (Fintype.card_congr e).trans (Fintype.card_finset_len r)

end ThreePlane.Exchange.Letters
