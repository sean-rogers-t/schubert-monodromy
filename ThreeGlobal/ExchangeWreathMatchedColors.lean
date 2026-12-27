module

public import ThreeGlobal.ExchangeWreathComparison

/-!
# Equal colors on corresponding labels

For each pair of synchronized cliques take one simultaneous swap. If
unequal labels were the shorter comparison, a third label would violate
separation inside a clique. In degree two we use the shorter matching.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters

variable {G I Ω Y D C : Type} [Group G] [LinearOrder D] [Fintype Y] [DecidableEq Y]
  {π : G →* Perm Ω} {q : G →* Perm I} {e : Ω ≃ I × Y}
  {d : Ω → Ω → D} {B : Setoid I} {color : Ω → C} {A : Set G}

/-- One simultaneous swap per pair of linked cliques, with the strict
comparison and, for two letters, the correct orientation. -/
def MatchedSwaps (π : G →* Perm Ω) (e : Ω ≃ I × Y) (B : Setoid I)
    (d : Ω → Ω → D) (A : Set G) : Prop :=
  ∀ i k, B.r i k → i ≠ k → ∃ g ∈ A, ∃ x y, x ≠ y ∧
    At π (natural Y) e g i i (swap x y) ∧ At π (natural Y) e g k k (swap x y) ∧
    d (e.symm (i,x)) (e.symm (k,x)) ≠ d (e.symm (i,y)) (e.symm (k,x)) ∧
    (Fintype.card Y = 2 → d (e.symm (i,x)) (e.symm (k,x)) <
      d (e.symm (i,y)) (e.symm (k,x)))

/-- The shorter comparison of two swaps of a generator of nearest
displacement forces equality of the associated rank invariant. -/
def EqualOnShorter (p : Perm Ω) (d : Ω → Ω → D) (color : Ω → C) : Prop :=
  ∀ x y, p x ≠ x → p y ≠ y → x ≠ y → p x ≠ y →
    d x y < d (p x) y → color x = color y

theorem MatchedSwaps.colors (m : MatchedSwaps π e B d A)
    (stage : Exact π q (natural Y) e B)
    (stable : ∀ g u v, color u = color v → color (π g u) = color (π g v))
    (separate : ∀ i, Function.Injective (fun x => color (e.symm (i,x))))
    (short : ∀ g ∈ A, EqualOnShorter (π g) d color) : Colors π e B color := by
  refine ⟨stable,separate,fun i k rel t => ?_⟩
  by_cases ik : i = k
  · rw [ik]
  obtain ⟨g,hg,x,y,ne,si,sk,diff,two⟩ := m i k rel ik
  have a : π g (e.symm (i,x)) = e.symm (i,y) := by
    rw [si.apply]
    change e.symm (i,swap x y x) = _
    rw [swap_apply_left]
  have b : π g (e.symm (i,y)) = e.symm (i,x) := by
    rw [si.apply]
    change e.symm (i,swap x y y) = _
    rw [swap_apply_right]
  have c : π g (e.symm (k,x)) = e.symm (k,y) := by
    rw [sk.apply]
    change e.symm (k,swap x y x) = _
    rw [swap_apply_left]
  have moved (j : I) : e.symm (j,x) ≠ e.symm (j,y) := fun eq =>
    ne (Prod.mk.inj (e.symm.injective eq)).2
  have apart (z : Y) : e.symm (i,z) ≠ e.symm (k,x) := fun eq =>
    ik (Prod.mk.inj (e.symm.injective eq)).1
  have transport (p : Perm Y) (r z : Y)
      (h : color (e.symm (i,r)) = color (e.symm (k,z))) :
      color (e.symm (i,p r)) = color (e.symm (k,p z)) := by
    obtain ⟨u,hu⟩ := stage.vertical (fun _ => p) (fun _ _ _ => rfl)
    have v := stable u _ _ h
    rw [hu,hu] at v
    exact v
  have mx : π g (e.symm (k,x)) ≠ e.symm (k,x) := by rw [c]; exact (moved k).symm
  have eq : color (e.symm (i,x)) = color (e.symm (k,x)) := by
    rcases lt_or_gt_of_ne diff with shorter|longer
    · exact short g hg _ _ (by rw [a]; exact (moved i).symm) mx
        (apart x) (by rw [a]; exact apart y) (by rwa [a])
    have h : color (e.symm (i,y)) = color (e.symm (k,x)) :=
      short g hg _ _ (by rw [b]; exact moved i) mx (apart y)
        (by rw [b]; exact apart x) (by rwa [b])
    obtain ⟨z,zx,zy⟩ := third_of_not_two (fun v => (two v).not_ge longer.le) ne
    have h' := transport (swap y z) y x h
    rw [swap_apply_left,swap_apply_of_ne_of_ne ne zx.symm] at h'
    exact (zy (separate i (h'.trans h.symm))).elim
  have ht := transport (swap x t) x x eq
  rwa [swap_apply_left] at ht

end ThreePlane.Exchange.Wreath
