module

public import ThreeGlobal.ExchangeWreathReorder

/-!
# Primitive parts transverse to the last coordinate

Within a transverse part every label is fixed by the stabilizer of every
other label. A subset stabilizer can fix only the subset and possibly its
complement. Three points of the part therefore include two equal labels.
Minimality then forces equality of labels throughout the part.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters Finset

variable {G Q I Ω Λ Y : Type} [Group G] [Group Q]
  {π : G →* Perm Ω} {q : Q →* Perm I} {α : Perm Λ →* Perm Y}
  {e : Ω ≃ I × Y} {R : Setoid Ω} {B : Setoid I} {j : ℕ}

/-- Equality of labels within a synchronization class. -/
def aligned (e : Ω ≃ I × Y) (B : Setoid I) : Setoid Ω where
  r x y := B.r (e x).1 (e y).1 ∧ (e x).2 = (e y).2
  iseqv := ⟨fun _ => ⟨B.refl _,rfl⟩,fun t => ⟨B.symm t.1,t.2.symm⟩,
    fun t u => ⟨B.trans t.1 u.1,t.2.trans u.2⟩⟩

theorem aligned_pair {i k : I} {x y : Y} :
    (aligned e B).r (e.symm (i,x)) (e.symm (k,y)) ↔ B.r i k ∧ x = y := by
  change B.r (e _).1 (e _).1 ∧ (e _).2 = (e _).2 ↔ _
  rw [e.apply_symm_apply,e.apply_symm_apply]

theorem Transport.aligned_invariant (tr : Transport π q α e B) (inv : Invariant q B) :
    Invariant π (aligned e B) := by
  apply invariant_iff.mpr
  intro g x y t
  obtain ⟨δ,σ,hc,hg⟩ := tr.forward g
  change B.r (e (π g x)).1 (e (π g y)).1 ∧ (e (π g x)).2 = (e (π g y)).2
  rw [hg.apply,hg.apply]
  exact ⟨(inv δ _ _).mpr t.1,by dsimp; rw [hc _ _ t.1,t.2]⟩

theorem fixed_complement [Fintype Λ] [DecidableEq Λ] {s t : Subsets Λ j}
    (size : 2*j ≤ Fintype.card Λ) (ne : s ≠ t)
    (fix : ∀ p, subsetAction Λ j p s = s → subsetAction Λ j p t = t) :
    s.valᶜ = t.val := by
  obtain ⟨u,hu,us⟩ := not_subset.mp (show ¬t.val ⊆ s.val from fun h =>
    ne (Subtype.ext (eq_of_subset_of_card_le h (s.prop.trans t.prop.symm).le).symm))
  apply eq_of_subset_of_card_le
  · intro v hv
    have eq := fix (swap u v) (swap_fixed s (iff_of_false us (mem_compl.mp hv)))
    have ht := ((tracks_subsetAction Λ j) (swap u v) t u).mpr hu
    change swap u v u ∈ (subsetAction Λ j (swap u v) t).val at ht
    rw [eq,swap_apply_left] at ht
    exact ht
  rw [card_compl,s.prop,t.prop]
  omega

theorem Minimal.transverse (minimal : Minimal π R) (inv : Invariant π (fibers e))
    (nle : ¬R ≤ fibers e) {i : I} {x y : Y} (rel : R.r (e.symm (i,x)) (e.symm (i,y))) :
    x = y := by
  by_contra ne
  exact nle (minimal _ inv _ _ rel (fibers_pair.mpr rfl)
    (fun h => ne (Prod.mk.inj (e.symm.injective h)).2))

theorem Exact.transverse_fix (stage : Exact π q α e B)
    (inv : Invariant π R) (minimal : Minimal π R) (nle : ¬R ≤ fibers e)
    {i k : I} {x y : Y} (rel : R.r (e.symm (i,x)) (e.symm (k,y)))
    (p : Perm Λ) (hp : α p x = x) : α p y = y := by
  obtain ⟨g,hg⟩ := stage.vertical (fun _ => p) (fun _ _ _ => rfl)
  have t := (inv g _ _).mpr rel
  rw [hg,hg,hp] at t
  exact minimal.transverse (stage.transport.projects.pull (invariant_bot q)) nle
    (R.trans (R.symm t) rel)

theorem Exact.transverse_class [Nontrivial Y] (stage : Exact π q α e B)
    (moves : ∀ x y, ∃ p, α p x = y) (inv : Invariant π R)
    (minimal : Minimal π R) (nle : ¬R ≤ fibers e)
    {i k : I} {x y : Y} (rel : R.r (e.symm (i,x)) (e.symm (k,y))) : B.r i k := by
  by_contra bad
  obtain ⟨z,ne⟩ := exists_ne x
  obtain ⟨p,rfl⟩ := moves x z
  obtain ⟨g,hg,off⟩ := stage.isolate i p
  have t := (inv g _ _).mpr rel
  rw [hg,off k bad] at t
  exact ne (minimal.transverse (stage.transport.projects.pull (invariant_bot q)) nle
    (R.trans t (R.symm rel)))

end ThreePlane.Exchange.Wreath

