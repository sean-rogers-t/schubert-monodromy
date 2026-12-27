module

public import ThreeGlobal.ExchangeUnorderedFirst
public import ThreeGlobal.ExchangeBinom

@[expose] public section

namespace ThreePlane.Exchange.Wreath.Unordered

open Multiset

variable {a b t l d p q v w : ℕ} {xs ys : List (ℕ × ℕ)} {A B : Multiset ℕ}

theorem next_eq (a : ℕ) : (a+1).choose a = a+1 := by
  rw [Nat.choose_symm_of_eq_add (rfl : a+1 = a+1),Nat.choose_one_right]

theorem after_eq (a : ℕ) : (a+2).choose a = (a+2).choose 2 :=
  Nat.choose_symm_of_eq_add rfl

theorem tri_eq (a : ℕ) : 2 * (a+2).choose 2 = (a+2)*(a+1) := by
  rw [Nat.two_mul_choose_two,show a+2-1 = a+1 by omega]

theorem low_strict (ha : 2 ≤ a) (h : a ≤ b) (g : b ≤ a+2) : b.choose a < a*b := by
  have m : 2*b ≤ a*b := Nat.mul_le_mul_right _ ha
  rcases show b=a ∨ b=a+1 ∨ b=a+2 by omega with rfl|rfl|rfl
  · rw [Nat.choose_self]; omega
  · rw [next_eq]; omega
  · rw [after_eq]
    have s := tri_eq a
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm _ a] at s
    omega

theorem low_two (ha : 2 ≤ a) (h : a ≤ b) (g : b ≤ a+2) (hx : Valid xs) :
    Two (bag ((a+b,a)::xs)) (b.choose a) (a*b) := by
  apply Two.on_bag _ hx
  rw [whole_last (by omega)]
  apply two_cons _ (low_strict ha h g).le
  refine ⟨seg_mem.mpr ⟨1,by omega,by omega,by rw [Nat.choose_one_right,Nat.choose_one_right]⟩,?_⟩
  intro c hc
  obtain ⟨u,lo,hi,rfl⟩ := seg_mem.mp hc
  exact middle ha h lo (by omega)

theorem high_two (ha : 2 ≤ a) (h : a+3 ≤ b) (hx : Valid xs) :
    Two (bag ((a+b,a)::xs)) (a*b) (min (a.choose 2 * b.choose 2) (b.choose a)) := by
  apply Two.on_bag _ hx
  rw [whole_first (by omega)]
  apply two_cons _ (le_min (high_second ha h).1 (high_last ha h).1)
  refine ⟨?_,?_⟩
  · rcases min_choice (a.choose 2 * b.choose 2) (b.choose a) with u|u
    · rw [u]
      exact seg_mem.mpr ⟨2,by omega,by omega,rfl⟩
    · rw [u]
      exact seg_mem.mpr ⟨a,by omega,by omega,by rw [Nat.choose_self,one_mul]⟩
  · intro c hc
    obtain ⟨u,lo,hi,rfl⟩ := seg_mem.mp hc
    have gg := interval (by omega : a ≤ b) le_rfl (by omega : 2 ≤ u) (by omega : u ≤ a)
    rw [Nat.choose_self,one_mul] at gg
    exact gg

theorem repeated_only (hx : Valid xs) (h : Two (bag xs) v v) : v = 10 := by
  cases xs with
  | nil => exact False.elim (notMem_zero _ h.1.1)
  | cons k xs =>
    obtain ⟨N,a⟩ := k
    obtain ⟨⟨ha,hb⟩,ht⟩ := List.forall_mem_cons.mp hx
    change 1 ≤ a at ha
    change 2*a ≤ N at hb
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ N by omega)
    by_cases one : a = 1
    · subst a
      obtain rfl := h.1.unique (one_min b ht)
      have s := h.2.1
      rw [singleton,erase_cons_head] at s
      have := large ht s
      omega
    by_cases lo : b ≤ a+2
    · obtain ⟨u,w⟩ := h.unique (low_two (by omega) (by omega) lo ht)
      have := low_strict (by omega : 2 ≤ a) (by omega) lo
      omega
    obtain ⟨rfl,e⟩ := h.unique (high_two (by omega) (by omega : a+3 ≤ b) ht)
    rcases min_choice (a.choose 2 * b.choose 2) (b.choose a) with u|u
    · obtain ⟨rfl,rfl⟩ := (high_second (by omega : 2 ≤ a) (by omega : a+3 ≤ b)).2.mp (e.trans u)
      rfl
    · obtain ⟨rfl,rfl⟩ := (high_last (by omega : 2 ≤ a) (by omega : a+3 ≤ b)).2.mp (e.trans u)
      rfl

end ThreePlane.Exchange.Wreath.Unordered
