module

public import ThreeGlobal.ExchangeWreathComparison

/-!
# Orientation on moved fibers and on the two sides of a local swap

A generator moving a parent cannot reverse its sign on an edge of that
fiber. A generator fixing a parent cannot reverse its sign along an edge
in a slice containing a given letter and missing its image.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Wreath

open Equiv Letters Finset Relation

variable {G Ω I Λ Z : Type} [Group G]
    {π : G →* Perm Ω} {g : G} {j : ℕ} {i k : I} {p : Perm Λ}
    {e : Ω ≃ I × Subsets Λ j} {s : Ω → Z}

theorem johnson_constant (f : Subsets Λ j → Z)
    (eq : ∀ a b, Adj a.val b.val → f a = f b) (x y : Subsets Λ j) : f x = f y := by
  have all (t : Finset Λ) (w : ReflTransGen Adj x.val t) : ∀ h : t.card = j, f x = f ⟨t,h⟩ := by
    induction w with
    | refl => exact fun _ => rfl
    | tail _ h ih =>
      intro ht
      exact (ih (h.card.trans ht)).trans (eq _ _ h)
  exact all y.val (johnson_connected (x.prop.trans y.prop.symm)) y.prop

theorem Oriented.whole (o : Oriented π e g s) (m : At π (subsetAction Λ j) e g i k p)
    (ne : i ≠ k) (x y : Subsets Λ j) :
    s (e.symm (i,x)) = s (e.symm (i,y)) := by
  have diff (u v : Subsets Λ j) : π g (e.symm (i,u)) ≠ e.symm (i,v) := by
    rw [m.apply]
    exact fun eq => ne (Prod.mk.inj (e.symm.injective eq)).1.symm
  exact johnson_constant (fun z => s (e.symm (i,z)))
    (fun a b h => o.adjacent i a b h (diff _ _) (diff _ _) (diff _ _)) x y

theorem Oriented.family (o : Oriented π e g s)
    (stage : ∀ u, ∃ l p, At π (subsetAction Λ j) e g u l p)
    {x y : Ω} (same : (e x).1 = (e y).1)
    (moved : (e (π g x)).1 ≠ (e x).1) : s x = s y := by
  obtain ⟨⟨i,x⟩,rfl⟩ := e.symm.surjective x
  obtain ⟨⟨k,y⟩,rfl⟩ := e.symm.surjective y
  rw [e.apply_symm_apply,e.apply_symm_apply] at same
  change i = k at same
  subst k
  obtain ⟨l,p,w⟩ := stage i
  rw [w,e.apply_symm_apply] at moved
  exact o.whole w (Ne.symm moved) x y

theorem At.moves_slice (m : At π (subsetAction Λ j) e g i i p)
    {a : Λ} {x y : Subsets Λ j} (ax : a ∈ x.val) (by' : p a ∉ y.val) :
    π g (e.symm (i,x)) ≠ e.symm (i,y) := by
  rw [m.apply]
  intro h
  have e := (Prod.mk.inj (e.symm.injective h)).2
  exact by' (e ▸ ((tracks_subsetAction Λ j) p x a).mpr ax)

theorem Oriented.slice (o : Oriented π e g s) (m : At π (subsetAction Λ j) e g i i p)
    {a : Λ} {x y : Subsets Λ j} (ax : a ∈ x.val) (bx : p a ∉ x.val)
    (ay : a ∈ y.val) (by' : p a ∉ y.val) :
    s (e.symm (i,x)) = s (e.symm (i,y)) :=
  slice_constant (fun z => s (e.symm (i,z)))
    (fun u v hu ku hv kv h => o.adjacent i u v h
      (m.moves_slice hu ku) (m.moves_slice hv kv) (m.moves_slice hu kv)) ax bx ay by'

theorem At.letters_involutive [Fintype Λ] (m : At π (subsetAction Λ j) e g i i p)
    (inv : Function.Involutive (π g)) (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ) :
    Function.Involutive p := by
  have eq : p * p = 1 := by
    apply subsetAction_injective lo (by omega)
    rw [map_mul,map_one]
    apply Perm.ext
    intro t
    have h := inv (e.symm (i,t))
    rw [m.apply,m.apply] at h
    exact (Prod.mk.inj (e.symm.injective h)).2
  intro t
  exact congrArg (fun q : Perm Λ => q t) eq

end ThreePlane.Exchange.Wreath
