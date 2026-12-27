module

public import ThreeGlobal.ExchangeWreathChain

/-!
# Recognizing primitive parts of size at least three

A partition with primitive stabilizer actions admits no proper nontrivial
invariant refinement. In a transitive action any invariant partition
meeting it in a nontrivial pair must therefore contain it.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters Finset

variable {G Q I Ω Λ Y : Type} [Group G] [Group Q]
  {π : G →* Perm Ω} {q : Q →* Perm I} {α : Perm Λ →* Perm Y}
  {e : Ω ≃ I × Y} {R T : Setoid Ω} {B : Setoid I} {j : ℕ}

/-- Minimality among nontrivial invariant equivalences, expressed via meets. -/
def Minimal (π : G →* Perm Ω) (R : Setoid Ω) : Prop :=
  ∀ T, Invariant π T → ∀ x y, R.r x y → T.r x y → x ≠ y → R ≤ T

/-- There are two other points in each class. -/
def Large (R : Setoid Ω) : Prop :=
  ∀ x, ∃ y z, R.r x y ∧ R.r x z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z

theorem fibers_large (three : ∀ a : Y, ∃ b c, a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    Large (fibers e) := by
  intro x
  obtain ⟨⟨i,a⟩,rfl⟩ := e.symm.surjective x
  obtain ⟨b,c,ab,ac,bc⟩ := three a
  have inj : Function.Injective (fun y => e.symm (i,y)) :=
    fun _ _ h => (Prod.mk.inj (e.symm.injective h)).2
  exact ⟨e.symm (i,b),e.symm (i,c),fibers_pair.mpr rfl,fibers_pair.mpr rfl,
    inj.ne ab,inj.ne ac,inj.ne bc⟩

theorem subset_three [Fintype Λ] (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ)
    (size : 4 ≤ Fintype.card Λ)
    (s : Subsets Λ j) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  classical
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < s.val.card by rw [s.prop]; omega)
  obtain ⟨b,hb,c,hc,ne⟩ := one_lt_card.mp (show 1 < s.valᶜ.card by rw [card_compl,s.prop]; omega)
  let t := subsetAction Λ j (swap a b) s
  let u := subsetAction Λ j (swap a c) s
  have bt : b ∈ t.val := ((swap_move s ha (mem_compl.mp hb)) b).mpr (.inl rfl)
  have cu : c ∈ u.val := ((swap_move s ha (mem_compl.mp hc)) c).mpr (.inl rfl)
  have bu : b ∉ u.val := fun h =>
    ((swap_move s ha (mem_compl.mp hc)) b).mp h |>.elim ne (fun v => mem_compl.mp hb v.2)
  exact ⟨t,u,fun h => mem_compl.mp hb (h.symm ▸ bt),fun h => mem_compl.mp hc (h.symm ▸ cu),
    fun h => bu (h ▸ bt)⟩

theorem minimal_of_primitive (trans : ∀ x y, ∃ g, π g x = y)
    (inv : Invariant π (fibers e)) (prim : Primitive α)
    (stab : ∀ i p, ∃ g, At π α e g i i p) : Minimal π (fibers e) := by
  intro T ht x y r t ne u v
  obtain ⟨⟨i,a⟩,rfl⟩ := e.symm.surjective u
  obtain ⟨⟨k,b⟩,rfl⟩ := e.symm.surjective v
  intro h
  obtain rfl := fibers_pair.mp h
  let S := T.comap fun z => e.symm (i,z)
  have hs : Invariant α S := by
    intro p c d
    obtain ⟨g,hg⟩ := stab i p
    simpa only [hg.apply] using! ht g (e.symm (i,c)) (e.symm (i,d))
  rcases prim S (invariant_iff.mp hs) with small|all
  · obtain ⟨g,hg⟩ := trans x (e.symm (i,a))
    have h1 := (inv g _ _).mpr r
    have h2 := (ht g _ _).mpr t
    have h3 := (π g).injective.ne ne
    obtain ⟨⟨l,c⟩,eq⟩ := e.symm.surjective (π g y)
    rw [hg,← eq] at h1 h2 h3
    obtain rfl := fibers_pair.mp h1
    exact (h3 (congrArg (fun z => e.symm (i,z)) (small a c h2))).elim
  exact all a b

theorem Exact.no_large_refinement [Fintype Λ] {d : Ω ≃ I × Subsets Λ j}
    (stage : Exact π q (subsetAction Λ j) d B) (size : 2*j ≤ Fintype.card Λ)
    (inv : Invariant π R) (large : Large R) (le : R ≤ fibers d) : R = fibers d := by
  apply le_antisymm le
  intro x y
  obtain ⟨⟨i,a⟩,rfl⟩ := d.symm.surjective x
  obtain ⟨⟨k,b⟩,rfl⟩ := d.symm.surjective y
  intro h
  obtain rfl := fibers_pair.mp h
  have hr := stage.restrict_fiber inv i
  by_contra bad
  have proper : ¬∀ u v, R.r (d.symm (i,u)) (d.symm (i,v)) := fun t => bad (t a b)
  obtain ⟨u,v,ru,rv,au,av,uv⟩ := large (d.symm (i,a))
  obtain ⟨⟨l,c⟩,rfl⟩ := d.symm.surjective u
  obtain ⟨⟨m,z⟩,rfl⟩ := d.symm.surjective v
  obtain rfl := fibers_pair.mp (le ru)
  obtain rfl := fibers_pair.mp (le rv)
  have inj := fun {u v} (h : u = v) => congrArg (fun w => d.symm (i,w)) h
  exact uv (inj (hr.unique_other size proper (s := a) (t := c) (u := z)
    ru rv (fun eq => au (inj eq)) (fun eq => av (inj eq))))

end ThreePlane.Exchange.Wreath

