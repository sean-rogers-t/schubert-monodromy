module

public import ThreeGlobal.ExchangeUnorderedShort
public import ThreeGlobal.ExchangeCount

@[expose] public section

namespace ThreePlane.Exchange.Wreath.Unordered

open Multiset

variable {a b t l d p q v w : ℕ} {xs ys : List (ℕ × ℕ)} {A B : Multiset ℕ}

theorem len_le (hp : 1 ≤ p) (hb : a ≤ b) (hq : p ≤ q) (ne : (a+b,a) ≠ (4,2))
    (hx : Fits A a b) (hy : Fits A p q) : a ≤ p := by
  by_contra! lt
  rcases eq_or_lt_of_le hp with h|h
  · subst p
    exact no_singleton (by omega) hb ne hx hy
  exact no_short h lt hb hq hx hy

theorem same_width (ha : 1 ≤ a) (hx : Fits A a b) (hy : Fits A a q) : b = q := by
  have g : whole a b = whole a q := by
    rcases le_total ((a+b).choose a) ((a+q).choose a) with h|h
    · exact eq_of_le_of_card_le (hx.prefix_le hy h) (by rw [whole_card,whole_card])
    exact (eq_of_le_of_card_le (hy.prefix_le hx h) (by rw [whole_card,whole_card])).symm
  rw [whole_eq,whole_eq,coe_eq_coe] at g
  have d : (a+b).choose a = (a+q).choose a := by
    rw [← levelCounts_sum (by omega : a ≤ a+b),← levelCounts_sum (by omega : a ≤ a+q),
      g.sum_eq]
  exact Nat.add_left_cancel (subset_parameters_unique ha (by omega : a ≤ a+b) rfl rfl rfl d).2

theorem head (ha : 1 ≤ a) (hp : 1 ≤ p) (hb : a ≤ b) (hq : p ≤ q)
    (ne : (a+b,a) ≠ (4,2)) (ne' : (p+q,p) ≠ (4,2))
    (hx : Fits A a b) (hy : Fits A p q) :
    (a+b,a) = (p+q,p) := by
  obtain rfl := le_antisymm (len_le hp hb hq ne hx hy) (len_le ha hq hb ne' hy hx)
  obtain rfl := same_width ha hx hy
  rfl

theorem cons_ne (z : ℕ × ℕ) (hx : Valid (z::xs)) : bag (z::xs) ≠ bag [] := by
  obtain ⟨N,a⟩ := z
  obtain ⟨⟨h,_⟩,_⟩ := List.forall_mem_cons.mp hx
  change 1 ≤ a at h
  intro g
  have c := congrArg card g
  simp only [bag,towerCounts,coe_card,List.length_append,levelCounts_length,
    List.length_nil] at c
  omega

theorem injective (hx : Valid xs) (hy : Valid ys) (nx : (4,2) ∉ xs) (ny : (4,2) ∉ ys)
    (e : bag xs = bag ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons z ys => exact False.elim (cons_ne z hy e.symm)
  | cons z xs ih =>
    cases ys with
    | nil => exact False.elim (cons_ne z hx e)
    | cons y ys =>
      obtain ⟨N,a⟩ := z
      obtain ⟨M,p⟩ := y
      obtain ⟨⟨ha,hN⟩,tx⟩ := List.forall_mem_cons.mp hx
      obtain ⟨⟨hp,hM⟩,ty⟩ := List.forall_mem_cons.mp hy
      dsimp only at ha hN hp hM
      obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ N by omega)
      obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (show p ≤ M by omega)
      have nn := fun {u v : ℕ × ℕ} {xs : List (ℕ × ℕ)} (h : v ∉ u::xs) =>
        show u ≠ v ∧ v ∉ xs from ⟨fun g => h (List.mem_cons.mpr (.inl g.symm)),
          fun g => h (List.mem_cons.mpr (.inr g))⟩
      have px := fits_bag a b tx
      rw [e] at px
      have g := head ha hp (by omega) (by omega) (nn nx).1 (nn ny).1 px (fits_bag p q ty)
      rw [g] at e ⊢
      rw [ih tx ty (nn nx).2 (nn ny).2 (cancel p q e)]

end ThreePlane.Exchange.Wreath.Unordered
