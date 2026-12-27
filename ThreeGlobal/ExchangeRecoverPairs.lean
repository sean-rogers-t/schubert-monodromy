module

public import ThreeGlobal.ExchangeRecoverBottom
public import ThreeGlobal.ExchangeCountSubsets

/-!
# Pair orbits in a full layer

Inside a fiber the ordered-pair invariant is the intersection size.
For different fibers only the ordered pair of indices matters.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters

variable {G H Ω Ψ Q I Λ Y : Type} [Group G] [Group H] [Group Q] {π : G →* Perm Ω}
  {ρ : H →* Perm Ψ} {q : Q →* Perm I} {α : Perm Λ →* Perm Y} {e : Ω ≃ I × Y}
  {x y z w : Ω}

/-- Being in the same orbit of ordered pairs. -/
def PairOrbit (π : G →* Perm Ω) (x y z w : Ω) : Prop :=
  ∃ g, π g x = z ∧ π g y = w

theorem PairOrbit.relabel {f : Ω ≃ Ψ} (a : SameAction π ρ f) :
    PairOrbit π x y z w ↔ PairOrbit ρ (f x) (f y) (f z) (f w) := by
  constructor
  · rintro ⟨g,rfl,rfl⟩
    obtain ⟨h,hh⟩ := a.forward g
    exact ⟨h,(hh x).symm,(hh y).symm⟩
  rintro ⟨h,hx,hy⟩
  obtain ⟨g,hg⟩ := a.backward h
  exact ⟨g,f.injective ((hg _).trans hx),f.injective ((hg _).trans hy)⟩

theorem Exact.siblings (stage : Exact π q α e ⊥) (trans : ∀ i k, ∃ δ, q δ i = k)
    (xy : (fibers e).r x y) (zw : (fibers e).r z w) :
    PairOrbit π x y z w ↔ PairOrbit α (e x).2 (e y).2 (e z).2 (e w).2 := by
  rw [fibers_iff] at xy zw
  constructor
  · rintro ⟨g,rfl,rfl⟩
    obtain ⟨δ,σ,_,hg⟩ := stage.forward g
    refine ⟨σ (e x).1,?_⟩
    rw [hg.apply,hg.apply,xy]
    exact ⟨rfl,rfl⟩
  rintro ⟨p,hx,hy⟩
  obtain ⟨δ,hδ⟩ := trans (e x).1 (e z).1
  obtain ⟨g,hg⟩ := stage.backward δ (fun _ => p) (constant_bot _)
  refine ⟨g,e.injective ?_,e.injective ?_⟩
  · rw [hg.apply]
    exact Prod.ext hδ hx
  rw [hg.apply,← xy]
  exact Prod.ext (hδ.trans zw) hy

theorem Exact.different (stage : Exact π q α e ⊥)
    (moves : ∀ a b, ∃ p, α p a = b) (xy : ¬(fibers e).r x y) :
    PairOrbit π x y z w ↔ PairOrbit q (e x).1 (e y).1 (e z).1 (e w).1 := by
  classical
  rw [fibers_iff] at xy
  constructor
  · rintro ⟨g,rfl,rfl⟩
    obtain ⟨δ,σ,_,hg⟩ := stage.forward g
    exact ⟨δ,(hg.first x).symm,(hg.first y).symm⟩
  rintro ⟨δ,hx,hy⟩
  obtain ⟨p,hp⟩ := moves (e x).2 (e z).2
  obtain ⟨t,ht⟩ := moves (e y).2 (e w).2
  let σ := fun i => if (e x).1 = i then p else t
  obtain ⟨g,hg⟩ := stage.backward δ σ (constant_bot _)
  refine ⟨g,e.injective ?_,e.injective ?_⟩
  · rw [hg.apply,show σ (e x).1 = p from ite_eq_left rfl]
    exact Prod.ext hx hp
  rw [hg.apply,show σ (e y).1 = t from ite_eq_right xy]
  exact Prod.ext hy ht

theorem Exact.intersection_iff [Fintype Λ] [DecidableEq Λ] {j : ℕ}
    {c : Ω ≃ I × Subsets Λ j} (stage : Exact π q (subsetAction Λ j) c ⊥)
    (trans : ∀ i k, ∃ δ, q δ i = k)
    (xy : (fibers c).r x y) (zw : (fibers c).r z w) :
    PairOrbit π x y z w ↔
      ((c x).2.val ∩ (c y).2.val).card = ((c z).2.val ∩ (c w).2.val).card :=
  (stage.siblings trans xy zw).trans (subset_pair_iff _ _ _ _)

end ThreePlane.Exchange.Wreath
