module

public import ThreeGlobal.ExchangeDecodeDegree
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Data.Multiset.MapFold
public import Mathlib.Data.Multiset.Count

@[expose] public section

namespace ThreePlane.Exchange.Wreath.Unordered

/- Blocks are separated by their degree, regardless of their internal ordering. -/

open Multiset

abbrev Valid (xs : List (ℕ × ℕ)) := ∀ k ∈ xs, 1 ≤ k.2 ∧ 2*k.2 ≤ k.1

def bag (xs : List (ℕ × ℕ)) : Multiset ℕ := towerCounts xs

def seg (a b t l : ℕ) : Multiset ℕ :=
  (List.range l).map fun u => a.choose (t+u+1) * b.choose (t+u+1)

def whole (a b : ℕ) := seg a b 0 a

def scale (d : ℕ) (S : Multiset ℕ) := S.map (fun c => d*c)

variable {a b t l d p q v w : ℕ} {xs ys : List (ℕ × ℕ)} {A B : Multiset ℕ}

theorem seg_mem : v ∈ seg a b t l ↔ ∃ u, t < u ∧ u ≤ t+l ∧
    a.choose u * b.choose u = v := by
  simp only [seg,mem_coe,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨u,h,rfl⟩
    exact ⟨t+u+1,by omega,by omega,rfl⟩
  · rintro ⟨u,h,g,rfl⟩
    refine ⟨u-t-1,by omega,?_⟩
    rw [show t+(u-t-1)+1 = u by omega]

theorem whole_mem : v ∈ whole a b ↔ ∃ u, 1 ≤ u ∧ u ≤ a ∧
    a.choose u * b.choose u = v := by
  simp only [whole,seg_mem,zero_add,Nat.lt_iff_add_one_le]

theorem seg_first (a b t l : ℕ) : seg a b t (l+1) =
    a.choose (t+1) * b.choose (t+1) ::ₘ seg a b (t+1) l := by
  simp [seg,List.range_succ_eq_map,List.map_map,Function.comp_def,
    Nat.add_right_comm t 1,Nat.add_assoc]

theorem seg_last (a b t l : ℕ) : seg a b t (l+1) =
    a.choose (t+l+1) * b.choose (t+l+1) ::ₘ seg a b t l := by
  simp [seg,List.range_succ]

theorem whole_first (h : 1 ≤ a) (b : ℕ) : whole a b =
    a*b ::ₘ seg a b 1 (a-1) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  simp only [whole,seg_first,zero_add,Nat.choose_one_right,Nat.succ_sub_one]

theorem whole_last (h : 1 ≤ a) (b : ℕ) : whole a b =
    b.choose a ::ₘ seg a b 0 (a-1) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  simp only [whole,seg_last,zero_add,Nat.choose_self,one_mul,Nat.succ_sub_one]

theorem whole_eq (a b : ℕ) : whole a b = ↑(levelCounts (a+b) a) := by
  simp [whole,seg,levelCounts]

theorem bag_eq (a b : ℕ) (xs : List (ℕ × ℕ)) : bag ((a+b,a)::xs) =
    whole a b + scale ((a+b).choose a) (bag xs) := by
  rw [whole_eq]
  rfl

theorem small (h : v ∈ whole a b) : v < (a+b).choose a := by
  rw [whole_eq,mem_coe] at h
  rw [← levelCounts_sum (by omega : a ≤ a+b)]
  exact Nat.lt_succ_of_le (List.le_sum_of_mem h)

theorem large (hx : Valid xs) (h : v ∈ scale d (bag xs)) : d ≤ v := by
  obtain ⟨w,hw,rfl⟩ := mem_map.mp h
  exact Nat.le_mul_of_pos_right _ (towerCounts_pos hx w hw)

theorem filter_bag (a b : ℕ) (hx : Valid xs) (h : d ≤ (a+b).choose a) :
    (bag ((a+b,a)::xs)).filter (· < d) = (whole a b).filter (· < d) := by
  rw [bag_eq,filter_add,filter_eq_nil.mpr (fun _ hc => not_lt.mpr (h.trans (large hx hc))),
    add_zero]

theorem prefix_le (hx : Valid xs) (hy : Valid ys)
    (e : bag ((a+b,a)::xs) = bag ((p+q,p)::ys))
    (h : (a+b).choose a ≤ (p+q).choose p) : whole a b ≤ whole p q := by
  have g := filter_bag a b hx le_rfl
  rw [e,filter_bag p q hy h,(filter_eq_self (s := whole a b) (p := (· < (a+b).choose a))).mpr
    (fun _ hv => small hv)] at g
  rw [← g]
  exact filter_le _ _

theorem whole_card (a b : ℕ) : (whole a b).card = a := by
  rw [whole_eq,coe_card,levelCounts_length]

theorem shorter (hx : Valid xs) (hy : Valid ys)
    (e : bag ((a+b,a)::xs) = bag ((p+q,p)::ys))
    (h : p < a) : whole p q ≤ whole a b := by
  apply prefix_le hy hx e.symm
  by_contra! h'
  have z := card_le_card (prefix_le hx hy e h'.le)
  rw [whole_card,whole_card] at z
  omega

theorem cancel (a b : ℕ) (e : bag ((a+b,a)::xs) = bag ((a+b,a)::ys)) :
    bag xs = bag ys := by
  rw [bag_eq,bag_eq,add_right_inj] at e
  exact map_injective (f := fun c => (a+b).choose a * c)
    (fun _ _ h => Nat.eq_of_mul_eq_mul_left (Nat.choose_pos (by omega)) h) e

end ThreePlane.Exchange.Wreath.Unordered
