module

public import ThreeGlobal.ExchangeWindowObserve
public import ThreeGlobal.ExchangeTruncate

/-! The two kinds of local tests read the entire truncated list, including
the order and all repetitions of the levels. -/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

open Equiv Letters Finset
open scoped Classical

variable {G Q Ω I Λ : Type} [Group G] [Group Q] [Fintype Λ]
    {π : G →* Perm Ω} {q : Q →* Perm I} {z : Ω → Ω → ℕ} {w : I → I → ℕ}
    {xs : List (ℕ × ℕ)} {j L : ℕ} {e : Ω ≃ I × Subsets Λ j}
    {bs : List ℕ} {cut : ℕ → Bool} {test : Probe}

theorem parse_eq (a : Numbering π xs z) (o : Observes z L bs cut test)
    (len : bs.length = offDiagonal xs) (fuel : ℕ) (enough : bs.length ≤ fuel) :
    parse cut test L fuel bs = truncate L xs := by
  induction a generalizing bs fuel with
  | point _ =>
    have empty : bs = [] := List.eq_nil_of_length_eq_zero len
    subst bs
    cases fuel <;> rfl
  | @layer _ _ _ I Λ _ _ _ _ π q j e xs w prev lo hi stage ih =>
    change bs.length = j + offDiagonal xs at len
    cases fuel with
    | zero => omega
    | succ fuel =>
      have le : j ≤ bs.length := by omega
      have before (i : ℕ) (hi' : 1 ≤ i) (lt : i < j) : cut (atIndex bs i) ≠ true := by
        have bad := interior prev e hi (r := i+1) (by omega) lt
        rw [Marks,ite_eq_left rfl] at bad
        exact mt (o.boundary i (by omega)).mp bad
      have stop (h : j < bs.length) : cut (atIndex bs j) = true :=
        (o.boundary j h).mpr ((closed_older prev e hi (Nat.succ_pos 0)).mpr (first_closed prev))
      have spec (i : ℕ) (lt : i < j) (t : ℕ) (ht : t+2 ≤ L) :
          test (atIndex bs (j-1)) (atIndex bs i) t = true ↔
            (t+1)*j+(i+1) ≤ Fintype.card Λ := by
        rw [o.apart _ (by omega) _ (by omega) t ht,Nat.sub_add_cancel lo]
        exact apart_first prev e hi (Nat.succ_pos i) lt t
      rw [parse_step lo le before stop,letters_eq lo hi spec]
      rw [ih (o.tail prev hi) (by rw [List.length_drop]; omega)
        fuel (by rw [List.length_drop]; omega)]
      rfl

theorem recover_eq (a : Numbering π xs z) (o : Observes z L bs cut test)
    (len : bs.length = offDiagonal xs) :
    recover cut test L bs = truncate L xs :=
  parse_eq a o len _ le_rfl

end ThreePlane.Exchange.Wreath.Local
