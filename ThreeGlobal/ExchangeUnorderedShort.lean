module

public import ThreeGlobal.ExchangeUnorderedSingle
public import ThreeGlobal.ExchangeTriangular
public import ThreeGlobal.ExchangeTail

@[expose] public section

namespace ThreePlane.Exchange.Wreath.Unordered

open Multiset

variable {a b t l d p q v w : ℕ} {xs ys : List (ℕ × ℕ)} {A B : Multiset ℕ}

theorem no_high (hp : 2 ≤ p) (ha : p < a) (hb : a+3 ≤ b) (hq : p ≤ q)
    (eq : a*b = p*q) (inc : whole p q ≤ whole a b) : False := by
  have big : p+4 ≤ q := by
    by_contra! h
    have s := Nat.mul_lt_mul_of_lt_of_le ha (show q ≤ b by omega) (by omega)
    omega
  have gap := two_bounds hp ha hb big eq.symm
  have c := Multiset.mem_of_le inc
    (whole_mem.mpr ⟨2,by omega,by omega,rfl⟩)
  obtain ⟨u,lo,hi,m⟩ := whole_mem.mp c
  rcases lt_or_eq_of_le hi with h|rfl
  · rcases eq_or_lt_of_le lo with e|e
    · subst u
      rw [Nat.choose_one_right,Nat.choose_one_right] at m
      exact gap.1.ne m
    · have l := high_middle (by omega) hb e h
      rw [m] at l
      exact gap.2.not_ge l
  · rw [Nat.choose_self,one_mul] at m
    exact no_tail hp ha hb big eq.symm m

theorem high_contradiction (hp : 2 ≤ p) (ha : p < a) (hb : a+3 ≤ b) (hq : p ≤ q)
    (hx : Fits A a b) (hy : Fits A p q) : False := by
  have h := hx.high (by omega : 2 ≤ a) hb
  by_cases lo : q ≤ p+2
  · have same := h.1.unique (hy.low hp hq lo).1
    have l := low_strict hp hq lo
    have r := Nat.mul_le_mul ha.le (by omega : q ≤ b)
    omega
  exact no_high hp ha hb hq (h.1.unique (hy.high hp (by omega : p+3 ≤ q)).1)
    (hx.shorter hy ha)

theorem low_both (hp : 2 ≤ p) (ha : p < a) (hb : a ≤ b) (hq : p ≤ q)
    (hb' : b ≤ a+2) (hq' : q ≤ p+2) (first : b.choose a = q.choose p)
    (second : a*b = p*q) : False := by
  have lt : b < q := by
    by_contra! g
    have s := Nat.mul_lt_mul_of_lt_of_le ha g (by omega)
    omega
  have e : b = a := by omega
  have f : q = p+2 := by omega
  rw [e,Nat.choose_self,f,after_eq] at first
  have l := tri_eq p
  have r := Nat.mul_le_mul (show 4 ≤ p+2 by omega) (show 3 ≤ p+1 by omega)
  omega

theorem no_short (hp : 2 ≤ p) (ha : p < a) (hb : a ≤ b) (hq : p ≤ q)
    (hx : Fits A a b) (hy : Fits A p q) : False := by
  by_cases low : b ≤ a+2
  case neg => exact high_contradiction hp ha (by omega) hq hx hy
  have h := hx.low (by omega : 2 ≤ a) hb low
  by_cases lo : q ≤ p+2
  · obtain ⟨f,g⟩ := h.unique (hy.low hp hq lo)
    exact low_both hp ha hb hq low lo f g
  have large : p+3 ≤ q := by omega
  obtain ⟨f,g⟩ := h.unique (hy.high hp large)
  rcases show b=a ∨ b=a+1 ∨ b=a+2 by omega with rfl|rfl|rfl
  · rw [Nat.choose_self] at f
    have := Nat.mul_le_mul hp hq
    omega
  · rw [next_eq] at f
    have bound : (p-1)*(q-1) ≤ p*q := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    have l : 4 * (p.choose 2 * q.choose 2) ≤ (a+1)*(a+1) := by
      rw [four_second_count,f]
      exact Nat.mul_le_mul_left _ bound
    have m := g.trans_le (min_le_left _ _)
    rw [Nat.add_mul,Nat.one_mul] at l
    have := Nat.mul_le_mul_right (a+1) (show 2 ≤ a by omega)
    omega
  · rw [after_eq] at f
    apply no_second hp ha large f.symm g
    intro u lo' hi
    have c := Multiset.mem_of_le (hx.shorter hy ha) (whole_mem.mpr ⟨u,lo',hi,rfl⟩)
    obtain ⟨v,hv,gv,ev⟩ := whole_mem.mp c
    exact ⟨v,hv,gv,ev.symm⟩

end ThreePlane.Exchange.Wreath.Unordered
