module

public import ThreeGlobal.ExchangeWreathColors
public import ThreeGlobal.ExchangeWreathSigned

/-!
# Signed distances and specialization of equal colors

A comparison records the strict inequality when signs are opposite.
For a projected generator the adjacency bound forces equal signs along
each edge between different swaps. Compatibility of signs across the two
levels transfers strictness upstairs, where specialization applies.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters

variable {G I J Ω Λ Y Z W D K C : Type} [Group G] [LinearOrder D] [LinearOrder K]
  {π : G →* Perm Ω} {q : G →* Perm I} {g : G} {e : Ω ≃ I × Y}
  {d : Ω → Ω → D} {r : I → I → K} {j : ℕ} {a : I ≃ J × Subsets Λ j}
  {color : Ω → C} {side : I → Z} {sign : Ω → W}

/-- Strict comparison for opposite signs. The case of two ends of the
same swap is included. -/
structure Comparison (p : Perm Ω) (d : Ω → Ω → D) (sign : Ω → W) : Prop where
  flip : ∀ x, p x ≠ x → sign (p x) ≠ sign x
  shorter : ∀ x y, p x ≠ x → p y ≠ y → sign x ≠ sign y → d x (p y) < d x y

/-- The specialization consequence on two distinct swaps. -/
def ShorterRule (p : Perm Ω) (d : Ω → Ω → D) (color : Ω → C) : Prop :=
  ∀ x y, p x ≠ x → p y ≠ y → x ≠ y → p x ≠ y → color x = color y →
    d x (p y) < d x y → color x = color (p y)

/-- The adjacency edges are shortest among all distinct pairs. -/
def NearestEdges (a : I ≃ J × Subsets Λ j) (r : I → I → K) : Prop :=
  ∀ i s t, Adj s.val t.val → ∀ x y, x ≠ y → r (a.symm (i,s)) (a.symm (i,t)) ≤ r x y

/-- Signs can be reversed simultaneously without changing this condition. -/
def CompatibleSigns (p : Perm I) (e : Ω ≃ I × Y) (side : I → Z) (sign : Ω → W) : Prop :=
  ∀ x y, p (e x).1 ≠ (e x).1 → p (e y).1 ≠ (e y).1 →
    side (e x).1 ≠ side (e y).1 → sign x ≠ sign y

theorem Comparison.oriented (s : Comparison (q g) r side) (edges : NearestEdges a r)
    (inv : Function.Involutive (q g)) : Oriented q a g side := by
  refine ⟨s.flip,fun i x y adj mx my diff => ?_⟩
  by_contra ne
  have pair : a.symm (i,x) ≠ q g (a.symm (i,y)) := fun eq =>
    diff (by rw [eq,inv])
  exact (s.shorter _ _ mx my ne).not_ge (edges i x y adj _ _ pair)

theorem Comparison.shortens (s : Comparison (π g) d sign)
    (proj : ∀ x, (e (π g x)).1 = q g (e x).1)
    (comp : CompatibleSigns (q g) e side sign) (law : ShorterRule (π g) d color) :
    Shortens π q e color g side := by
  have pos (i : I) (x : Y) : (e (e.symm (i,x))).1 = i := congrArg Prod.fst (e.apply_symm_apply _)
  have mv {i k : I} (ne : q g i ≠ k) (x y : Y) : π g (e.symm (i,x)) ≠ e.symm (k,y) :=
    fun eq => ne (by rw [← pos i x,← proj,eq,pos])
  intro i k x y mi mk diff other ne eq
  refine law _ _ (mv mi x x) (mv mk y y)
    (fun h => diff (Prod.mk.inj (e.symm.injective h)).1) (mv other x y) eq ?_
  exact s.shorter _ _ (mv mi x x) (mv mk y y)
    (comp _ _ (by rw [pos]; exact mi) (by rw [pos]; exact mk) (by rw [pos,pos]; exact ne))

theorem Signed.comparison {f : Ω → I} (s : Signed π f d g)
    (dist : PreservesDistance π d) : ∃ sign : Ω → Prop, Comparison (π g) d sign := by
  obtain ⟨S,ends,lt⟩ := s.signs
  refine ⟨(fun x => x ∈ S),?_,?_⟩
  · intro x hx eq
    change (π g x ∈ S) = (x ∈ S) at eq
    have inside := (ends x hx).elim id (fun h => eq ▸ h)
    have other : π g x ∈ S := eq.symm ▸ inside
    have v := lt _ other _ inside
    rw [s.involutive] at v
    exact (lt _ inside _ inside).not_ge v.le
  intro x y hx hy ne
  have disjoint (h : x ∈ S) (k : y ∈ S) : False := ne (propext (iff_of_true h k))
  by_cases h : x ∈ S
  · have k := (ends y hy).resolve_left (disjoint h)
    have v := lt x h _ k
    rwa [dist] at v
  have k : y ∈ S := Classical.byContradiction fun bad => ne (propext (iff_of_false h bad))
  have v := lt _ ((ends x hx).resolve_left h) y k
  rw [s.involutive] at v
  rw [← dist g x (π g y),s.involutive]
  exact v

end ThreePlane.Exchange.Wreath
