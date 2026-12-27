module

public import ThreeGlobal.ExchangeUnorderedMin

@[expose] public section

namespace ThreePlane.Exchange.Wreath.Unordered

open Multiset

variable {a b t l d p q v w : ℕ} {xs ys : List (ℕ × ℕ)} {A B : Multiset ℕ}

instance : Decidable (First A v) := by unfold First; infer_instance
instance : Decidable (Two A v w) := by unfold Two; infer_instance

/-- A first block can be checked without decoding the remaining list.
For a singleton level with alphabet two the only lookahead needed
is that a repeated second minimum must be twenty. -/
def Fits (A : Multiset ℕ) (a b : ℕ) : Prop :=
  A.filter (· < (a+b).choose a) = whole a b ∧
  (a = 1 → (∀ v ∈ A.erase b, b+1 ∣ v) ∧
    (b = 1 → ∀ v ∈ A, Two (A.erase 1) v v → v = 20))

instance : Decidable (Fits A a b) := by unfold Fits; infer_instance

theorem fits_bag (a b : ℕ) (hx : Valid xs) : Fits (bag ((a+b,a)::xs)) a b := by
  refine ⟨?_,?_⟩
  · rw [filter_bag a b hx le_rfl]
    exact filter_eq_self.mpr fun _ h => small h
  rintro rfl
  refine ⟨fun _ hv => singleton_dvd hv,?_⟩
  rintro rfl v _ h
  rw [singleton,erase_cons_head] at h
  obtain ⟨u,rfl,g⟩ := h.twice (by decide)
  rw [repeated_only hx g]

theorem Fits.prefix_le (h : Fits A a b) (g : Fits A p q)
    (le : (a+b).choose a ≤ (p+q).choose p) : whole a b ≤ whole p q := by
  rw [← h.1,← g.1]
  have g := filter_le (· < (a+b).choose a) (A.filter (· < (p+q).choose p))
  rw [filter_filter] at g
  have i (x : ℕ) : (x < (a+b).choose a ∧ x < (p+q).choose p) ↔ x < (a+b).choose a :=
    and_iff_left_of_imp (fun h => lt_of_lt_of_le h le)
  simpa only [i] using g

theorem Fits.shorter (h : Fits A a b) (g : Fits A p q)
    (lt : p < a) : whole p q ≤ whole a b := by
  apply g.prefix_le h
  by_contra! h'
  have z := card_le_card (h.prefix_le g h'.le)
  rw [whole_card,whole_card] at z
  omega

theorem Fits.split (g : Fits A a b) :
    ∃ R, A = whole a b + R ∧ ∀ c ∈ R, (a+b).choose a ≤ c := by
  refine ⟨A.filter (fun c => ¬ c < (a+b).choose a),?_,fun _ hc =>
    le_of_not_gt (mem_filter.mp hc).2⟩
  rw [← g.1,filter_add_not]

theorem Two.augment (h : Two A v w) (g : ∀ c ∈ B, w ≤ c) : Two (A+B) v w := by
  refine ⟨h.1.on_add (fun _ hc => (h.1.2 w (mem_of_mem_erase h.2.1)).trans (g _ hc)),?_⟩
  rw [erase_add_left_pos _ h.1.1]
  exact h.2.on_add g

theorem whole_bag (a b : ℕ) : bag [(a+b,a)] = whole a b := by
  rw [bag_eq]
  simp [bag,scale,towerCounts]

theorem Fits.two (g : Fits A a b) (h : Two (bag [(a+b,a)]) v w) : Two A v w := by
  obtain ⟨R,rfl,r⟩ := g.split
  rw [whole_bag] at h
  exact h.augment fun _ hc => (small (mem_of_mem_erase h.2.1)).le.trans (r _ hc)

theorem Fits.low (g : Fits A a b) (ha : 2 ≤ a) (h : a ≤ b) (l : b ≤ a+2) :
    Two A (b.choose a) (a*b) := g.two (low_two ha h l (by simp [Valid]))

theorem Fits.high (g : Fits A a b) (ha : 2 ≤ a) (h : a+3 ≤ b) :
    Two A (a*b) (min (a.choose 2 * b.choose 2) (b.choose a)) :=
  g.two (high_two ha h (by simp [Valid]))

theorem Fits.one (g : Fits A 1 b) : First A b := by
  have h := one_min b (xs := []) (by simp [Valid])
  rw [whole_bag] at h
  obtain ⟨R,rfl,r⟩ := g.split
  exact h.on_add fun _ hc => (small h.1).le.trans (r _ hc)

end ThreePlane.Exchange.Wreath.Unordered
