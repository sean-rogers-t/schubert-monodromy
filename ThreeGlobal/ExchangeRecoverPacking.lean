module

public import ThreeGlobal.ExchangeRecoverExpand

/-!
# Independent binary choices in an expanded tower

An adjacent pair (2,1),(3,1) can be left unchanged or compressed to
(4,2). These occurrences cannot overlap. The two possible prefixes
give a bijection with one binary choice times the remaining packings.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

variable {xs ys : List (ℕ × ℕ)} {a : ℕ × ℕ}

abbrev Packings (xs : List (ℕ × ℕ)) := {ys // expandSix ys = xs}

def ambiguityCount : List (ℕ × ℕ) → ℕ
  | [] => 0
  | a :: xs => ambiguityCount xs + if a = (2,1) ∧ xs.head? = some (3,1) then 1 else 0

namespace Packings

theorem peel (no : ¬(a = (2,1) ∧ xs.head? = some (3,1)))
    (h : expandSix ys = a :: xs) : ∃ zs, ys = a :: zs ∧ expandSix zs = xs := by
  cases ys with
  | nil => contradiction
  | cons y ys =>
    rw [expandSix] at h
    split at h
    · obtain ⟨rfl,rfl⟩ := List.cons.inj h
      exact (no ⟨rfl,rfl⟩).elim
    obtain ⟨rfl,eq⟩ := List.cons.inj h
    exact ⟨ys,rfl,eq⟩

def fixed (ok : a ≠ (4,2)) (no : ¬(a = (2,1) ∧ xs.head? = some (3,1))) :
    Packings xs ≃ Packings (a :: xs) := by
  let f : Packings xs → Packings (a :: xs) :=
    fun y => ⟨a :: y.val,by rw [expandSix,ite_eq_right ok,y.prop]⟩
  apply Equiv.ofBijective f
  constructor
  · exact fun _ _ h => Subtype.ext (List.cons.inj (congrArg Subtype.val h)).2
  rintro ⟨ys,h⟩
  obtain ⟨zs,rfl,hz⟩ := peel no h
  exact ⟨⟨zs,hz⟩,rfl⟩

def prepend : Packings xs × Bool → Packings ((2,1) :: (3,1) :: xs)
  | (y,true) => ⟨(4,2) :: y.val,by rw [expandSix,ite_eq_left rfl,y.prop]⟩
  | (y,false) => ⟨(2,1) :: (3,1) :: y.val,by simp [expandSix,y.prop]⟩

def pair (xs : List (ℕ × ℕ)) : Packings xs × Bool ≃ Packings ((2,1) :: (3,1) :: xs) := by
  apply Equiv.ofBijective prepend
  constructor
  · rintro ⟨x,_|_⟩ ⟨y,_|_⟩ h <;>
      have e := congrArg Subtype.val h <;> simp [prepend] at e
    · exact Prod.ext (Subtype.ext e) rfl
    exact Prod.ext (Subtype.ext e) rfl
  rintro ⟨_|⟨a,ys⟩,h⟩
  · contradiction
  rw [expandSix] at h
  split at h
  · rename_i eq
    subst a
    exact ⟨(⟨ys,(List.cons.inj (List.cons.inj h).2).2⟩,true),rfl⟩
  obtain ⟨rfl,rest⟩ := List.cons.inj h
  obtain ⟨zs,rfl,hz⟩ := peel (by simp) rest
  exact ⟨(⟨zs,hz⟩,false),rfl⟩

theorem empty : Nat.card (Packings []) = 1 := by
  have only (x : Packings []) : x.val = [] := by
    obtain ⟨_|⟨a,xs⟩,h⟩ := x
    · rfl
    rw [expandSix] at h
    split at h <;> contradiction
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun x y => Subtype.ext ((only x).trans (only y).symm)⟩,⟨⟨[],rfl⟩⟩⟩

theorem count (ok : (4,2) ∉ xs) :
    Nat.card (Packings xs) = 2 ^ ambiguityCount xs := by
  induction xs using List.twoStepInduction with
  | nil => exact empty
  | singleton a =>
    rw [← Nat.card_congr (fixed (a := a) (by grind) (by simp)),empty]
    simp [ambiguityCount]
  | cons_cons a b xs ih it =>
    by_cases merge : a = (2,1) ∧ b = (3,1)
    · obtain ⟨rfl,rfl⟩ := merge
      rw [← Nat.card_congr (pair xs),Nat.card_prod,ih (by simp at ok; exact ok),
        Nat.card_eq_fintype_card,Fintype.card_bool]
      simp [ambiguityCount,pow_succ]
    rw [← Nat.card_congr (fixed (a := a) (by grind) (by simpa using merge)),it b (by grind)]
    simp [ambiguityCount,merge]

end Packings

end ThreePlane.Exchange.Wreath
