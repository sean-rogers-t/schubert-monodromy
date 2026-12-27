module

public import ThreeGlobal.ExchangeUnorderedHead

@[expose] public section

namespace ThreePlane.Exchange.Wreath.Unordered

open Multiset

variable {a b t l d p q v w : ℕ} {xs ys : List (ℕ × ℕ)} {A B : Multiset ℕ}

variable {cs : List ℕ}

/-- The minimum leaves at most four possible complementary sizes
for each possible number of neighbors' distances inside the block. -/
def proposals (cs : List ℕ) : List (ℕ × ℕ) :=
  let v := cs.min?.getD 0
  (List.range cs.length).flatMap fun i =>
    let a := i+1
    [a,a+1,a+2,v/a].map fun b => (a,b)

def eligible (cs : List ℕ) (k : ℕ × ℕ) : Bool :=
  decide (1 ≤ k.1 ∧ k.1 ≤ k.2 ∧ (k.1+k.2,k.1) ≠ (4,2) ∧ Fits cs k.1 k.2)

def pick (cs : List ℕ) := (proposals cs).find? (eligible cs)

theorem proposals_mem (ha : 1 ≤ a) (hab : a ≤ b) (h : Fits cs a b) : (a,b) ∈ proposals cs := by
  have sub : whole a b ≤ (↑cs : Multiset ℕ) := by rw [← h.1]; exact filter_le _ _
  have bound := card_le_card sub
  rw [whole_card,coe_card] at bound
  have large (hb : a+3 ≤ b) : cs.min? = some (a*b) := by
    apply List.min?_eq_some_iff.mpr
    rcases eq_or_lt_of_le ha with e|e
    · subst a
      rw [one_mul]
      exact h.one
    exact (h.high e hb).1
  refine List.mem_flatMap.mpr ⟨a-1,List.mem_range.mpr (by omega),?_⟩
  dsimp only
  rw [Nat.sub_add_cancel ha]
  apply List.mem_map.mpr
  refine ⟨b,?_,rfl⟩
  by_cases hb : b ≤ a+2
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  rw [large (by omega)]
  simp [Nat.mul_div_cancel_left b ha]

theorem pick_correct (ha : 1 ≤ a) (hab : a ≤ b) (ne : (a+b,a) ≠ (4,2))
    (h : Fits cs a b) : pick cs = some (a,b) := by
  unfold pick
  cases e : (proposals cs).find? (eligible cs) with
  | none =>
    exact False.elim (List.find?_eq_none.mp e _ (proposals_mem ha hab h)
      (decide_eq_true ⟨ha,hab,ne,h⟩))
  | some k =>
    obtain ⟨p,q⟩ := k
    have eq := List.find?_some e
    simp only [eligible,decide_eq_true_eq] at eq
    obtain ⟨hp,hq,g,t⟩ := eq
    obtain ⟨u,rfl⟩ := Prod.mk.inj (head hp ha hq hab g ne t h)
    rw [Nat.add_left_cancel u]

def divide (cs : List ℕ) (D : ℕ) :=
  (cs.filter fun x => decide (¬ x < D)).map (fun x => x/D)

theorem divide_correct (h : (↑cs : Multiset ℕ) = bag ((a+b,a)::xs)) (hx : Valid xs) :
    (↑(divide cs ((a+b).choose a)) : Multiset ℕ) = bag xs := by
  have pre := (fits_bag a b hx).1
  have gt := filter_add_not (· < (a+b).choose a) (bag ((a+b,a)::xs))
  rw [pre] at gt
  conv at gt => rhs; rw [bag_eq]
  have eq := add_left_cancel gt
  rw [divide,← map_coe,← filter_coe,h,eq,scale,map_map]
  simp only [Function.comp_def,Nat.mul_div_cancel_left _
    (Nat.choose_pos (show a ≤ a+b by omega)),Multiset.map_id']

end ThreePlane.Exchange.Wreath.Unordered
