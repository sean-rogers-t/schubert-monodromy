module

public import ThreeGlobal.ExchangeUnorderedBase

@[expose] public section

namespace ThreePlane.Exchange.Wreath.Unordered

open Multiset

variable {a b t l d p q v w : ℕ} {xs ys : List (ℕ × ℕ)} {A B : Multiset ℕ}

def First (A : Multiset ℕ) (v : ℕ) : Prop := v ∈ A ∧ ∀ c ∈ A, v ≤ c

def Two (A : Multiset ℕ) (v w : ℕ) : Prop := First A v ∧ First (A.erase v) w

theorem First.unique (h : First A v) (g : First A w) : v = w :=
  le_antisymm (h.2 w g.1) (g.2 v h.1)

theorem Two.unique (h : Two A v w) (g : Two A p q) : v = p ∧ w = q := by
  obtain rfl := h.1.unique g.1
  exact ⟨rfl,h.2.unique g.2⟩

theorem First.on_add (h : First A v) (g : ∀ c ∈ B, v ≤ c) : First (A+B) v := by
  refine ⟨mem_add.mpr (.inl h.1),fun c hc => ?_⟩
  exact (mem_add.mp hc).elim (h.2 c) (g c)

theorem Two.on_bag (h : Two (whole a b) v w) (hx : Valid xs) :
    Two (bag ((a+b,a)::xs)) v w := by
  rw [bag_eq]
  refine ⟨h.1.on_add (fun _ hc => (small h.1.1).le.trans (large hx hc)),?_⟩
  rw [erase_add_left_pos _ h.1.1]
  exact h.2.on_add (fun _ hc => (small (mem_of_mem_erase h.2.1)).le.trans (large hx hc))

theorem two_cons (h : First A w) (le : v ≤ w) : Two (v ::ₘ A) v w := by
  refine ⟨⟨mem_cons_self _ _,fun c hc => ?_⟩,by rw [erase_cons_head]; exact h⟩
  rcases mem_cons.mp hc with rfl|g
  · exact le_rfl
  exact le.trans (h.2 _ g)

theorem singleton (b : ℕ) (xs : List (ℕ × ℕ)) : bag ((1+b,1)::xs) =
    b ::ₘ scale (b+1) (bag xs) := by
  rw [bag_eq,whole_first le_rfl,one_mul,Nat.choose_one_right,add_comm 1]
  simp [seg]

theorem one_min (b : ℕ) (hx : Valid xs) : First (bag ((1+b,1)::xs)) b := by
  rw [singleton]
  refine ⟨mem_cons_self _ _,fun c hc => ?_⟩
  rcases mem_cons.mp hc with rfl|g
  · exact le_rfl
  exact Nat.le_of_succ_le (large hx g)

theorem singleton_dvd (h : v ∈ (bag ((1+b,1)::xs)).erase b) : b+1 ∣ v := by
  rw [singleton,erase_cons_head] at h
  obtain ⟨c,_,rfl⟩ := mem_map.mp h
  exact dvd_mul_right _ _

theorem First.lift_scale (hd : 0 < d) (h : First (scale d A) v) :
    ∃ u, v = d*u ∧ First A u := by
  obtain ⟨u,hu,rfl⟩ := mem_map.mp h.1
  exact ⟨u,rfl,hu,fun c hc => Nat.le_of_mul_le_mul_left
    (h.2 _ (mem_map.mpr ⟨c,hc,rfl⟩)) hd⟩

theorem Two.twice (hd : 0 < d) (h : Two (scale d A) v v) :
    ∃ u, v = d*u ∧ Two A u u := by
  obtain ⟨u,rfl,g⟩ := h.1.lift_scale hd
  refine ⟨u,rfl,g,?_,fun c hc => g.2 _ (mem_of_mem_erase hc)⟩
  have hh := h.2.1
  have aux : scale d A = (d*u) ::ₘ scale d (A.erase u) := by
    conv => lhs; rw [← cons_erase g.1]
    rw [scale,map_cons]
    rfl
  rw [aux,erase_cons_head] at hh
  obtain ⟨x,m,e⟩ := mem_map.mp hh
  obtain rfl := Nat.eq_of_mul_eq_mul_left hd e
  exact m

end ThreePlane.Exchange.Wreath.Unordered
