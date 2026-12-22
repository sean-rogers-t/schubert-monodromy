module

public import Std

@[expose] public section

/-!
Two criteria for full symmetric monodromy.

A predicate H on self-maps records membership. For a permutation group its
elements are injective. On a finite set each injective self-map is a
permutation. We prove that H contains every injective self-map. For a
subgroup this gives equality with the full symmetric group. The list xs
enumerates the sheets, possibly with repetitions. The proofs do not
require inverse closure of H.
-/

namespace SchubertPermutations

variable {α : Type} [DecidableEq α] {H : (α → α) → Prop}

structure Closed (H : (α → α) → Prop) : Prop where
  one : H id
  mul : ∀ {f g}, H f → H g → H (f ∘ g)

/-- Exchanging a point with itself means doing nothing. -/
def swap (a b x : α) := if x = a then b else if x = b then a else x

@[simp] theorem swap_left (a b : α) : swap a b a = b := by simp [swap]

@[simp] theorem swap_right (a b : α) : swap a b b = a := by
  by_cases h : b = a <;> simp [swap, h]

@[simp] theorem swap_self (a : α) : swap a a = id := by
  funext x
  by_cases h : x = a <;> simp [swap, h]

theorem swap_fixed {a b x : α} (ha : x ≠ a) (hb : x ≠ b) : swap a b x = x := by
  simp [swap, ha, hb]

@[simp] theorem swap_twice (a b x : α) : swap a b (swap a b x) = x := by
  by_cases ha : x = a
  · subst x; simp
  by_cases hb : x = b
  · subst x; simp
  rw [swap_fixed ha hb, swap_fixed ha hb]

theorem swap_injective (a b : α) : Function.Injective (swap a b) :=
  Function.LeftInverse.injective (swap_twice a b)

theorem conjugate (a b x y : α) :
    swap a b ∘ swap x y ∘ swap a b = swap (swap a b x) (swap a b y) := by
  funext z
  have h (w : α) (ne : z ≠ swap a b w) : swap a b z ≠ w :=
    fun e => ne (by rw [← e, swap_twice])
  simp only [Function.comp_apply]
  by_cases hx : z = swap a b x
  · subst z; simp
  by_cases hy : z = swap a b y
  · subst z; simp
  rw [swap_fixed (h x hx) (h y hy), swap_twice, swap_fixed hx hy]

/-- Remove one point of the support by composing with the swap of x and f x. -/
theorem of_all_swaps (C : Closed H) (all : ∀ x y, H (swap x y))
    (xs : List α) (covers : ∀ x, x ∈ xs) : ∀ f, Function.Injective f → H f := by
  have aux (ys : List α) (f : α → α) (inj : Function.Injective f)
      (fixes : ∀ z, z ∉ ys → f z = z) : H f := by
    induction ys generalizing f with
    | nil =>
      have e : f = id := funext fun z => fixes z (by simp)
      exact e.symm ▸ C.one
    | cons x ys ih =>
      have h : H (swap x (f x) ∘ f) := by
        apply ih _ ((swap_injective _ _).comp inj)
        intro z hz
        by_cases eq : z = x
        · subst z; simp
        have fixed := fixes z (by simp [eq, hz])
        have ne : f z ≠ x := by rw [fixed]; exact eq
        exact (swap_fixed ne (inj.ne eq)).trans fixed
      have e : swap x (f x) ∘ (swap x (f x) ∘ f) = f := by
        funext z; simp
      rw [← e]
      exact C.mul (all _ _) h
  exact fun f inj => aux xs f inj fun z hz => False.elim (hz (covers z))

/-- A normal subgroup containing one genuine transposition contains every
permutation. Normality is expressed using an arbitrary pair of inverse maps. -/
theorem normal_contains_transposition (xs : List α) (covers : ∀ x, x ∈ xs)
    (C : Closed H)
    (normal : ∀ p q f : α → α, p ∘ q = id → q ∘ p = id → H f → H (p ∘ f ∘ q))
    {a b : α} (distinct : a ≠ b) (member : H (swap a b)) :
    ∀ f, Function.Injective f → H f := by
  have move (p q u v : α) (h : H (swap u v)) :
      H (swap (swap p q u) (swap p q v)) := by
    have inv : swap p q ∘ swap p q = id := funext (swap_twice p q)
    rw [← conjugate]
    exact normal _ _ _ inv inv h
  apply of_all_swaps C _ xs covers
  intro x y
  by_cases eq : x = y
  · rw [eq, swap_self]; exact C.one
  -- First move a to x, then move the other endpoint to y while fixing x.
  have h := move a x a b member
  rw [swap_left] at h
  have ne := (swap_injective a x).ne distinct
  rw [swap_left] at ne
  have finish := move (swap a x b) y _ _ h
  rw [swap_fixed ne eq, swap_left] at finish
  exact finish

/-- A finite product of swaps belonging to H, including the empty product. -/
inductive Word (H : (α → α) → Prop) : (α → α) → Prop where
  | nil : Word H id
  | cons {a b f} : H (swap a b) → Word H f → Word H (swap a b ∘ f)

theorem swap_symm (a b : α) : swap a b = swap b a := by
  funext z
  by_cases ha : z = a
  · subst z; simp
  by_cases hb : z = b
  · subst z; simp
  rw [swap_fixed ha hb, swap_fixed hb ha]

/-- Two consecutive edges of a path give the swap of its endpoints. -/
theorem swap_path (C : Closed H) {x y z : α}
    (xy : H (swap x y)) (yz : H (swap y z)) : H (swap x z) := by
  by_cases h : x = y
  · rw [h]; exact yz
  by_cases e : x = z
  · rw [e, swap_self]; exact C.one
  have step := C.mul yz (C.mul xy yz)
  rw [conjugate, swap_fixed h e, swap_left] at step
  exact step

/-- Follow a point through a product of transpositions. -/
theorem swap_along_word (C : Closed H) (x : α) {f : α → α} (w : Word H f) :
    H (swap x (f x)) := by
  induction w with
  | nil => rw [id, swap_self]; exact C.one
  | @cons a b g ab _ ih =>
    apply swap_path C ih
    simp only [Function.comp_apply]
    by_cases ha : g x = a
    · rw [ha, swap_left]; exact ab
    by_cases hb : g x = b
    · rw [hb, swap_right, swap_symm b a]; exact ab
    rw [swap_fixed ha hb, swap_self]
    exact C.one

/-- A transitive group generated by transpositions contains every permutation. -/
theorem transitive_generated_by_transpositions (xs : List α) (covers : ∀ x, x ∈ xs)
    (C : Closed H) (transitive : ∀ x y, ∃ f, H f ∧ f x = y)
    (generated : ∀ f, H f → Word H f) :
    ∀ f, Function.Injective f → H f := by
  apply of_all_swaps C _ xs covers
  intro x y
  obtain ⟨f, hf, e⟩ := transitive x y
  rw [← e]
  exact swap_along_word C x (generated f hf)

end SchubertPermutations
