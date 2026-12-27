module

public import ThreeGlobal.ExchangeUnorderedPick
public import ThreeGlobal.ExchangeUnorderedExpand

@[expose] public section

namespace ThreePlane.Exchange.Wreath.Unordered

open Multiset

variable {a b t l d p q v w : ℕ} {xs ys : List (ℕ × ℕ)} {A B : Multiset ℕ}

variable {cs : List ℕ} {r : ℕ}

/-- Peel one normalized level at a time. Fuel is the original number
of entries. An invalid proposal can be discarded at any step. -/
def peel : ℕ → List ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | r+1, cs =>
    match pick cs with
    | none => []
    | some (a,b) => (a+b,a) :: peel r (divide cs ((a+b).choose a))

theorem peel_correct (hx : Valid xs) (nx : (4,2) ∉ xs)
    (bound : xs.length ≤ r) (eq : (↑cs : Multiset ℕ) = bag xs) : peel r cs = xs := by
  induction xs generalizing cs r with
  | nil =>
    have nil : cs = [] := by
      have h := congrArg card eq
      simp [bag,towerCounts] at h
      exact h
    subst cs
    cases r <;> rfl
  | cons k xs ih =>
    obtain ⟨N,a⟩ := k
    cases r with
    | zero => simp at bound
    | succ r =>
      obtain ⟨⟨ha,hN⟩,ht⟩ := List.forall_mem_cons.mp hx
      dsimp only at ha hN
      obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ N by omega)
      have ne : (a+b,a) ≠ (4,2) := fun e => nx (List.mem_cons.mpr (.inl e.symm))
      have f : Fits cs a b := by rw [eq]; exact fits_bag a b ht
      rw [peel,pick_correct ha (by omega) ne f]
      exact congrArg (List.cons _) (ih ht (fun h => nx (List.mem_cons.mpr (.inr h)))
        (Nat.le_of_succ_le_succ bound) (divide_correct eq ht))

theorem length_le (hx : Valid xs) : xs.length ≤ (bag xs).card := by
  rw [bag,coe_card,towerCounts_length]
  induction xs with
  | nil => simp
  | cons k xs ih =>
    obtain ⟨⟨lo,_⟩,h⟩ := List.forall_mem_cons.mp hx
    simp only [List.map_cons,List.length_cons,List.sum_cons]
    have := ih h
    omega

def decode (cs : List ℕ) : Option (List (ℕ × ℕ)) :=
  let xs := peel cs.length cs
  if Valid xs ∧ (4,2) ∉ xs ∧ ↑cs = bag xs then some xs else none

theorem decode_correct :
    decode cs = some xs ↔ Valid xs ∧ (4,2) ∉ xs ∧ ↑cs = bag xs := by
  constructor
  · intro e
    unfold decode at e
    dsimp only at e
    split at e
    · rename_i h
      exact Option.some.inj e ▸ h
    contradiction
  rintro ⟨hx,nx,eq⟩
  have len := length_le hx
  rw [← eq,coe_card] at len
  simp only [decode,peel_correct hx nx len eq]
  exact ite_eq_left ⟨hx,nx,eq⟩

theorem decode_expanded (hx : Valid xs) (eq : (↑cs : Multiset ℕ) = bag xs) :
    decode cs = some (expandSix xs) :=
  decode_correct.mpr ⟨(expandSix_parameters _).mpr hx,expandSix_reduced _,eq.trans (expand xs)⟩

theorem decode_none :
    decode cs = none ↔ ¬ ∃ xs, Valid xs ∧ (↑cs : Multiset ℕ) = bag xs := by
  constructor
  · rintro h ⟨xs,hx,g⟩
    rw [decode_expanded hx g] at h
    contradiction
  intro h
  cases hr : decode cs with
  | none => rfl
  | some xs =>
    obtain ⟨u,_,e⟩ := decode_correct.mp hr
    exact False.elim (h ⟨xs,u,e⟩)

end ThreePlane.Exchange.Wreath.Unordered
