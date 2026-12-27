module

public import ThreeGlobal.ExchangeJohnsonGrid

/-!
# The neighborhood grid of a subset and the improving rectangles

Each neighbor of s removes one letter and inserts another. A step
decreases distance to t exactly on the rectangle (s ∖ t) × (t ∖ s).
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Letters.Johnson

open Equiv Finset

variable {Λ : Type} [DecidableEq Λ] {j : ℕ}

abbrev Cell (s : Subsets Λ j) := {a // a ∈ s.val} × {b // b ∉ s.val}

def dist (s t : Subsets Λ j) : ℕ := (s.val \ t.val).card

theorem dist_symm (s t : Subsets Λ j) : dist s t = dist t s := by
  rw [dist,dist,card_sdiff,card_sdiff,s.prop,t.prop,inter_comm]

def step (s : Subsets Λ j) (p : Cell s) : Subsets Λ j :=
  subsetAction Λ j (swap p.1.val p.2.val) s

theorem replaced (s : Subsets Λ j) (p : Cell s) :
    Replace s.val (step s p).val p.1.val p.2.val :=
  swap_move s p.1.prop p.2.prop

theorem removed (s : Subsets Λ j) (p : Cell s) :
    s.val \ (step s p).val = {p.1.val} := by
  have ne : p.1.val ≠ p.2.val := fun h => p.2.prop (h ▸ p.1.prop)
  ext x
  rw [mem_sdiff,replaced s p x,mem_singleton]
  by_cases e : x = p.1.val
  · simp [e,p.1.prop,ne]
  simp [e]
  exact fun h _ => h

theorem inserted (s : Subsets Λ j) (p : Cell s) :
    (step s p).val \ s.val = {p.2.val} := by
  ext x
  rw [mem_sdiff,replaced s p x,mem_singleton]
  by_cases e : x = p.2.val
  · simp [e,p.2.prop]
  simp [e]

theorem dist_step (s : Subsets Λ j) (p : Cell s) : dist s (step s p) = 1 := by
  rw [dist,removed,card_singleton]

theorem step_injective (s : Subsets Λ j) : Function.Injective (step s) := by
  intro p q h
  apply Prod.ext <;> apply Subtype.ext <;> apply singleton_inj.mp
  · rw [← removed,← removed,h]
  rw [← inserted,← inserted,h]

theorem exists_step {s t : Subsets Λ j} (h : dist s t = 1) : ∃ p, step s p = t := by
  obtain ⟨a,ha⟩ := card_eq_one.mp (show (s.val \ t.val).card = 1 from h)
  obtain ⟨b,hb⟩ := card_eq_one.mp (show (t.val \ s.val).card = 1 from (dist_symm t s).trans h)
  obtain ⟨ai,ao⟩ := mem_sdiff.mp (ha.symm ▸ mem_singleton_self a : a ∈ s.val \ t.val)
  obtain ⟨bi,bo⟩ := mem_sdiff.mp (hb.symm ▸ mem_singleton_self b : b ∈ t.val \ s.val)
  let p : Cell s := (⟨a,ai⟩,⟨b,bo⟩)
  refine ⟨p,Subtype.ext ((replaced s p).unique ?_)⟩
  intro x
  change x ∈ t.val ↔ x = b ∨ x ≠ a ∧ x ∈ s.val
  constructor
  · intro hx
    by_cases hs : x ∈ s.val
    · exact .inr ⟨fun e => ao (e ▸ hx),hs⟩
    exact .inl (mem_singleton.mp (hb ▸ mem_sdiff.mpr ⟨hx,hs⟩ : x ∈ ({b} : Finset Λ)))
  rintro (rfl|⟨ne,xs⟩)
  · exact bi
  by_contra xt
  exact ne (mem_singleton.mp (ha ▸ mem_sdiff.mpr ⟨xs,xt⟩ : x ∈ ({a} : Finset Λ)))

private theorem edit (s t : Finset Λ) {a : Λ} (h : a ∉ s) :
    ((insert a s) \ t).card = (s \ t).card + if a ∈ t then 0 else 1 := by
  by_cases ht : a ∈ t
  · rw [ite_eq_left ht,insert_sdiff_of_mem s ht,Nat.add_zero]
  rw [ite_eq_right ht,insert_sdiff_of_notMem s ht,
    card_insert_of_notMem (fun he => h (mem_sdiff.mp he).1)]

theorem one_move (s t : Subsets Λ j) (p : Cell s) :
    dist (step s p) t + (if p.1.val ∈ t.val then 0 else 1) =
      dist s t + (if p.2.val ∈ t.val then 0 else 1) := by
  have eq := edit (s.val.erase p.1.val) t.val (notMem_erase p.1.val s.val)
  rw [insert_erase p.1.prop] at eq
  rw [dist,dist,(replaced s p).eq,edit _ _ (fun he => p.2.prop (mem_of_mem_erase he)),eq]
  exact Nat.add_right_comm _ _ _

theorem improves (s t : Subsets Λ j) (p : Cell s) :
    dist (step s p) t < dist s t ↔ p.1.val ∉ t.val ∧ p.2.val ∈ t.val := by
  have eq := one_move s t p
  split_ifs at eq <;> simp_all
  omega

theorem grid_relation (s : Subsets Λ j) (p q : Cell s) :
    dist (step s p) (step s q) ≤ 1 ↔ shares p q := by
  have ne : p.1.val ≠ q.2.val := fun h => q.2.prop (h ▸ p.1.prop)
  have eq := one_move s (step s q) p
  rw [dist_step] at eq
  have left : p.1.val ∈ (step s q).val ↔ p.1 ≠ q.1 := by
    rw [replaced,Subtype.ext_iff.ne]
    simp [ne,p.1.prop]
  have right : p.2.val ∈ (step s q).val ↔ p.2 = q.2 := by
    rw [replaced,Subtype.ext_iff]
    simp [p.2.prop]
  simp only [left,right] at eq
  unfold shares
  split_ifs at eq <;> simp_all

end ThreePlane.Exchange.Letters.Johnson
