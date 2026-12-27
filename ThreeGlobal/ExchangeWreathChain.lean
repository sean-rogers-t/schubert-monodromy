module

public import ThreeGlobal.ExchangeWreathSlices

/-!
# Characterizing full wreath towers by the chain property

At a full step, an invariant equivalence either stays within fibers
or contains each fiber. In the first case comparisons take place on
one fiber, in the second on the base.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters

variable {G Q I Ω Λ Y : Type} [Group G] [Group Q]
  {π : G →* Perm Ω} {q : Q →* Perm I} {α : Perm Λ →* Perm Y}
  {e : Ω ≃ I × Y} {R T : Setoid Ω} {sync : Bool}

theorem Iterated.nonempty (h : Iterated sync π) : Nonempty Ω := by
  induction h with
  | point one => exact ⟨one.choose⟩
  | @layer _ _ _ _ _ _ _ _ _ _ _ _ _ e _ lo hi _ _ _ ih =>
    have := subset_nontrivial lo hi
    exact Nonempty.map e.symm inferInstance

/-- Partition by the first coordinate. -/
def fibers (e : Ω ≃ I × Y) : Setoid Ω := (⊥ : Setoid I).comap (fun x => (e x).1)

theorem fibers_iff {u v : Ω} : (fibers e).r u v ↔ (e u).1 = (e v).1 := Iff.rfl

theorem fibers_pair {i j : I} {x y : Y} :
    (fibers e).r (e.symm (i,x)) (e.symm (j,y)) ↔ i = j := by
  rw [fibers_iff,e.apply_symm_apply,e.apply_symm_apply]

theorem Exact.dichotomy (stage : Exact π q α e ⊥) (trans : ∀ i j, ∃ δ, q δ i = j)
    (moves : ∀ x y, ∃ p, α p x = y) (inv : Invariant π R) :
    R ≤ fibers e ∨ fibers e ≤ R := by
  by_cases h : ∀ i j x y, R.r (e.symm (i,x)) (e.symm (j,y)) → i = j
  · left
    intro u v
    obtain ⟨⟨i,x⟩,rfl⟩ := e.symm.surjective u
    obtain ⟨⟨j,y⟩,rfl⟩ := e.symm.surjective v
    exact fun r => fibers_pair.mpr (h i j x y r)
  push Not at h
  obtain ⟨i,j,x,y,r,ne⟩ := h
  right
  intro u v
  obtain ⟨⟨k,a⟩,rfl⟩ := e.symm.surjective u
  obtain ⟨⟨l,b⟩,rfl⟩ := e.symm.surjective v
  intro t
  obtain rfl := fibers_pair.mp t
  exact stage.crossing trans moves inv ne r k a b

theorem Exact.compare_inside (stage : Exact π q α e ⊥) (trans : ∀ i j, ∃ δ, q δ i = j)
    (hr : Invariant π R) (ht : Invariant π T) (le : R ≤ fibers e) (i : I)
    (onFiber : R.comap (fun x => e.symm (i,x)) ≤ T.comap (fun x => e.symm (i,x))) :
    R ≤ T := by
  intro u v
  obtain ⟨⟨j,x⟩,rfl⟩ := e.symm.surjective u
  obtain ⟨⟨k,y⟩,rfl⟩ := e.symm.surjective v
  intro r
  obtain rfl := fibers_pair.mp (le r)
  exact (stage.fiber_iff trans ht i j x y).mp (onFiber ((stage.fiber_iff trans hr i j x y).mpr r))

theorem compare_above (lr : fibers e ≤ R) (lt : fibers e ≤ T) (x : Y)
    (onBase : R.comap (fun i => e.symm (i,x)) ≤ T.comap (fun i => e.symm (i,x))) :
    R ≤ T := by
  intro u v
  obtain ⟨⟨i,a⟩,rfl⟩ := e.symm.surjective u
  obtain ⟨⟨j,b⟩,rfl⟩ := e.symm.surjective v
  intro r
  have rel : R.r (e.symm (i,x)) (e.symm (j,x)) :=
    R.trans (lr (fibers_pair.mpr rfl)) (R.trans r (lr (fibers_pair.mpr rfl)))
  exact T.trans (lt (fibers_pair.mpr rfl)) (T.trans (@onBase i j rel) (lt (fibers_pair.mpr rfl)))

theorem Exact.chain [Nonempty I] [Nonempty Y] (stage : Exact π q α e ⊥)
    (trans : ∀ i j, ∃ δ, q δ i = j) (moves : ∀ x y, ∃ p, α p x = y)
    (base : Chain q) (fiber : Chain α) : Chain π := by
  intro R T hr ht
  rcases stage.dichotomy trans moves hr with lr|lr <;>
    rcases stage.dichotomy trans moves ht with lt|lt
  · obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact (fiber _ _ (stage.restrict_fiber hr i) (stage.restrict_fiber ht i)).imp
      (stage.compare_inside trans hr ht lr i) (stage.compare_inside trans ht hr lt i)
  · exact .inl (lr.trans lt)
  · exact .inr (lt.trans lr)
  obtain ⟨x⟩ := (inferInstance : Nonempty Y)
  exact (base _ _ (stage.restrict_base hr x) (stage.restrict_base ht x)).imp
    (compare_above lr lt x) (compare_above lt lr x)

theorem Full.chain (full : Full π) : Chain π := by
  induction full with
  | point one =>
    obtain ⟨x,hx⟩ := one
    exact fun R T _ _ => .inl (fun a b _ => ((hx a).trans (hx b).symm) ▸ T.refl a)
  | layer prev lo hi _ allowed stage ih =>
    have := subset_nontrivial lo hi
    have := prev.nonempty
    rw [allowed rfl] at stage
    exact stage.chain prev.transitive subset_transitive ih (subset_chain hi)

theorem full_iff : Full π ↔ Recursive π ∧ Chain π :=
  ⟨fun h => ⟨h.recursive,h.chain⟩,fun h => h.1.full h.2⟩

end ThreePlane.Exchange.Wreath

