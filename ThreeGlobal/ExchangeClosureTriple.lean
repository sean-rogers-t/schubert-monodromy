module

public import ThreeGlobal.ExchangeClosureTriangles

/-!
# Full towers are 3-closed

Pair preservation already projects to the base. Use only the triple
witnesses on triangles to force the local letter actions. Realizing
all the resulting permutations together uses the full layer.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters
open scoped Classical

variable {G Q Ω I Λ Y : Type} [Group G] [Group Q] {π : G →* Perm Ω} {q : Q →* Perm I}
  {α : Perm Λ →* Perm Y} {σ : Perm Ω} {xs : List (ℕ × ℕ)}

theorem Exact.pair_descend [Nonempty Y] {e : Ω ≃ I × Y} (s : Exact π q α e ⊥)
    (h : σ ∈ pairClosure π) : ∃ δ ∈ pairClosure q, ∀ x, (e (σ x)).1 = δ (e x).1 := by
  have eq : fibers e = fibers (σ.trans e) := by
    ext x y
    obtain ⟨g,gx,gy⟩ := h x y
    obtain ⟨r,_,_,send⟩ := s.forward g
    rw [fibers_iff,fibers_iff,Equiv.trans_apply,Equiv.trans_apply,← gx,← gy,
      send.first,send.first,(q r).injective.eq_iff]
  obtain ⟨δ,hδ⟩ := equiv_of_fibers eq
  have proj (x) : (e (σ x)).1 = δ (e x).1 := (hδ x).symm
  refine ⟨δ,?_,proj⟩
  intro i k
  obtain ⟨x,rfl⟩ := first_surjective e i
  obtain ⟨y,rfl⟩ := first_surjective e k
  obtain ⟨g,gx,gy⟩ := h x y
  obtain ⟨r,_,_,send⟩ := s.forward g
  exact ⟨r,by rw [← proj,← gx,send.first],by rw [← proj,← gy,send.first]⟩

/-- It suffices to match the pairs and those triples for which the three
ordered pairs are in one orbit. -/
theorem Tower.member (a : Tower π xs) (h : σ ∈ pairClosure π) (u : Triangles π σ) :
    σ ∈ π.range := by
  induction a with
  | point one =>
    obtain ⟨x,hx⟩ := one
    exact ⟨1,Perm.ext fun y => (hx _).trans (hx _).symm⟩
  | @layer G Ω Q I Λ _ _ _ _ π q j e ys prev lo hi s ih =>
    have := subset_nontrivial lo hi
    obtain ⟨δ,hδ,proj⟩ := s.pair_descend h
    obtain ⟨r,rfl⟩ := ih hδ (u.descend s proj)
    have letter (i : I) : ∃ ξ, ∀ x, e (σ (e.symm (i,x))) =
        (q r i,subsetAction Λ j ξ x) := by
      obtain ⟨F,hf⟩ := local_permutation e proj i
      obtain ⟨ξ,rfl⟩ := Johnson.lift F lo hi (pair_local h s i F hf)
        (fun two _ => u.aligned s prev.full.transitive two hi i F hf)
      exact ⟨ξ,hf⟩
    choose p hp using letter
    obtain ⟨g,hg⟩ := s.backward r p (constant_bot _)
    refine ⟨g,Perm.ext fun x => e.injective ?_⟩
    obtain ⟨⟨i,y⟩,rfl⟩ := e.symm.surjective x
    exact (hg i y).trans (hp i y).symm

theorem Tower.triple_closed (a : Tower π xs) : tripleClosure π = π.range := by
  refine le_antisymm ?_ (range_le_tripleClosure _)
  intro σ h
  exact a.member (tripleClosure_le_pairClosure π h) (fun x y v _ _ => h x y v)

theorem Full.triple_closed (h : Full π) : tripleClosure π = π.range := by
  obtain ⟨_,a⟩ := h.tower
  exact a.triple_closed

/-- All triple witnesses can be replaced by one element. -/
theorem Full.triples_suffice (h : Full π) (σ : Perm Ω) :
    (∀ x y v, ∃ g, π g x = σ x ∧ π g y = σ y ∧ π g v = σ v) ↔ ∃ g, π g = σ :=
  SetLike.ext_iff.mp h.triple_closed σ

end ThreePlane.Exchange.Wreath
