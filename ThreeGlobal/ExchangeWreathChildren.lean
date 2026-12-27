module

public import ThreeGlobal.ExchangeWreathOpposite

/-!
# Eliminating nonsingleton classes of children

One generator moving a child within its bottom family suffices. Any
nontrivial invariant relation can be transported to this child. A proper
fiber restriction then forces the second child to be its complement.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters

variable {G H I J Λ Z : Type} [Group G] [Group H] [Fintype Λ]
  {q : G →* Perm I} {h : H →* Perm J} {j : ℕ} {d : I ≃ J × Subsets Λ j}
  {B : Setoid I} {g : G} {side : I → Z}

/-- Signs and the exclusion of internal moves eliminate the complement
case as well as the case of whole bottom fibers. -/
theorem Exact.discrete_of_oriented (stage : Exact q h (subsetAction Λ j) d ⊥)
    (prev : Full h) (hi : 2*j ≤ Fintype.card Λ) (b : Invariant q B)
    (orient : Oriented q d g side) (inv : Function.Involutive (q g))
    (noInternal : ∀ i, B.r i (q g i) → q g i = i)
    (equalSigns : ∀ i k, B.r i k → q g i ≠ i → side i = side k)
    {i : I} (within : (fibers d).r i (q g i)) (moved : q g i ≠ i) :
    B = ⊥ := by
  classical
  have le : B ≤ fibers d := by
    rcases stage.dichotomy prev.transitive subset_transitive b with t|t
    · exact t
    exact (moved (noInternal i (t within))).elim
  obtain ⟨⟨a,s⟩,rfl⟩ := d.symm.surjective i
  obtain ⟨δ,σ,_,hg⟩ := stage.forward g
  have eq := within
  rw [(hg a).apply,fibers_pair] at eq
  have act := hg a
  rw [← eq] at act
  have proper : ¬∀ x y, B.r (d.symm (a,x)) (d.symm (a,y)) := by
    intro all
    exact moved (noInternal _ (by rw [act.apply]; exact all _ _))
  have only (x : I) (r : B.r (d.symm (a,s)) x) : d.symm (a,s) = x := by
    obtain ⟨⟨k,t⟩,rfl⟩ := d.symm.surjective x
    obtain rfl := fibers_pair.mp (le r)
    by_contra ne
    have st : s ≠ t := fun e => ne (by rw [e])
    have complement := (stage.restrict_fiber b a).compl_of_ne hi proper st
      (s := s) (t := t) (st := r)
    exact orient.opposite inv act complement moved (equalSigns _ _ r moved)
  apply le_bot_iff.mp
  intro x y r
  obtain ⟨⟨k,t⟩,rfl⟩ := d.symm.surjective x
  obtain ⟨p,hp⟩ := subset_transitive t s
  obtain ⟨δ,hδ⟩ := prev.transitive k a
  obtain ⟨u,hu⟩ := stage.backward δ (fun _ => p) (constant_bot _)
  apply (q u).injective
  have rel := (b u _ _).mpr r
  rw [(hu k).apply,hδ,hp] at rel ⊢
  exact only _ rel

theorem Exact.discrete_of_generators [Fintype J] (stage : Exact q h (subsetAction Λ j) d ⊥)
    (prev : Full h) (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ) (b : Invariant q B)
    {S : Set G} (gen : Generates q S) (inv : ∀ g ∈ S, Function.Involutive (q g))
    (noInternal : ∀ g ∈ S, ∀ i, B.r i (q g i) → q g i = i)
    (signs : ∀ g ∈ S, ∃ side : I → Z, Oriented q d g side ∧
      ∀ i k, B.r i k → q g i ≠ i → side i = side k) : B = ⊥ := by
  classical
  have := subset_nontrivial lo hi
  have := prev.nonempty
  have : Nontrivial Λ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨g,hg,i,within,moved⟩ := stage.moving_generator
    (subsetAction_injective lo (by omega)) gen inv
  obtain ⟨u,v,w⟩ := signs g hg
  exact stage.discrete_of_oriented prev hi b v (inv g hg) (noInternal g hg) w within moved

end ThreePlane.Exchange.Wreath
