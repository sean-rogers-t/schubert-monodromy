module

public import ThreeGlobal.ExchangeUnorderedFits
public import ThreeGlobal.ExchangeDecodeFirst

@[expose] public section

namespace ThreePlane.Exchange.Wreath.Unordered

open Multiset

variable {a b t l d p q v w : ℕ} {xs ys : List (ℕ × ℕ)} {A B : Multiset ℕ}

theorem balanced (ha : 3 ≤ a) (hx : Valid xs) :
    Two ((bag ((a+a,a)::xs)).erase 1) (a*a) (a*a) := by
  have h := low_two (by omega : 2 ≤ a) le_rfl (by omega) hx
  rw [Nat.choose_self] at h
  refine ⟨h.2,?_,fun _ hc => h.2.2 _ (mem_of_mem_erase hc)⟩
  rw [bag_eq,whole_last (by omega),Nat.choose_self,cons_add,erase_cons_head,
    show a-1 = a-2+1 by omega,seg_first,zero_add,Nat.choose_one_right,cons_add,erase_cons_head]
  apply mem_add.mpr
  exact .inl (seg_mem.mpr ⟨a-1,by omega,by omega,by rw [Nat.choose_symm (by omega : 1 ≤ a),
    Nat.choose_one_right]⟩)

theorem impossible_balanced (ha : 3 ≤ a) (hx : Fits A a a) (hy : Fits A 1 1) : False := by
  have h := balanced ha (xs := []) (by simp [Valid])
  rw [whole_bag] at h
  have m : 1 ∈ whole a a := by rw [whole_last (by omega),Nat.choose_self]; exact mem_cons_self _ _
  obtain ⟨R,rfl,r⟩ := hx.split
  have g := h.augment (B := R) fun _ hc => (small (mem_of_mem_erase h.1.1)).le.trans (r _ hc)
  rw [← erase_add_left_pos R m] at g
  have := (hy.2 rfl).2 rfl _ (mem_of_mem_erase g.1.1) g
  rcases le_or_gt a 4 with lo|hi
  · have bound := Nat.mul_le_mul lo lo
    omega
  · have bound := Nat.mul_le_mul (show 5 ≤ a by omega) (show 5 ≤ a by omega)
    omega

theorem impossible_next (ha : 2 ≤ a) (h : a+1+1 ∣ a*(a+1)) : False := by
  have d := Nat.dvd_sub (dvd_mul_right (a+1+1) a) h
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (a+1),Nat.add_sub_cancel_left] at d
  have := Nat.le_of_dvd (by omega : 0 < a) d
  omega

theorem impossible_after (ha : 2 ≤ a) (h : (a+2).choose 2+1 ∣ a*(a+2)) : False := by
  have s := tri_eq a
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm _ a] at s
  have m : 2*(a+2) ≤ a*(a+2) := Nat.mul_le_mul_right _ ha
  have n := Nat.dvd_sub h (dvd_refl ((a+2).choose 2+1))
  have := Nat.le_of_dvd (by omega : 0 < a*(a+2) - ((a+2).choose 2+1)) n
  omega

theorem impossible_large (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : a*b+1 ∣ a.choose 2 * b.choose 2) : False := by
  have n := decodeAlphabet_pair ha hb
  rw [decodeAlphabet,ite_eq_left h] at n
  have h1 := Nat.mul_le_mul_right b ha
  have h2 := Nat.mul_le_mul_left a hb
  omega

theorem no_singleton (ha : 2 ≤ a) (hb : a ≤ b) (ne : (a+b,a) ≠ (4,2))
    (hx : Fits A a b) (hy : Fits A 1 q) : False := by
  have one := hy.one
  by_cases low : b ≤ a+2
  · have h := hx.low ha hb low
    obtain rfl := one.unique h.1
    have dv := (hy.2 rfl).1 _ h.2.1
    rcases show b=a ∨ b=a+1 ∨ b=a+2 by omega with rfl|rfl|rfl
    · rw [Nat.choose_self] at hy
      apply impossible_balanced _ hx hy
      by_contra! l
      exact ne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    · rw [next_eq] at dv
      exact impossible_next ha dv
    · rw [after_eq] at dv
      exact impossible_after ha dv
  have h := hx.high ha (by omega : a+3 ≤ b)
  obtain rfl := one.unique h.1
  apply impossible_large ha (by omega : 2 ≤ b)
  apply (hy.2 rfl).1
  obtain ⟨R,rfl,_⟩ := hx.split
  rw [whole_first (by omega),cons_add,erase_cons_head]
  exact mem_add.mpr (.inl (seg_mem.mpr ⟨2,by omega,by omega,rfl⟩))

end ThreePlane.Exchange.Wreath.Unordered
