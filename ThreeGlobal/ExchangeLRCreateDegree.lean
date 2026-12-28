module

public import ThreeGlobal.ExchangeLRCreateVector

/-! The signed creation evaluator returns the geometric degree directly. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Create

variable {k m : ℕ}

theorem steps_correct (I : Index k m) {l : List (Part k m)} {v : State}
    (h : Correct v l) (ys : List (Part k m)) :
    Correct (ys.foldl (multiply I) v) (ys.reverse ++ l) := by
  induction ys generalizing l v with
  | nil => exact h
  | cons y ys ih =>
    rw [List.foldl_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (multiply_correct I h y)

def accumulate : List (Part k m) → State
  | [] => seed (emptyPart k m)
  | [x] => seed x
  | x :: y :: ys => (y :: ys).foldl (multiply (index k m)) (seed x)

theorem accumulate_correct (l : List (Part k m)) :
    Correct (accumulate l) l := by
  match l with
  | [] => exact seed_empty
  | [x] => exact seed_correct (Slice.factor k m) x
  | x :: y :: ys =>
    have h := steps_correct (index k m) (seed_correct (Slice.factor k m) x) (y :: ys)
    exact h.perm (List.reverse_cons (a := x) (as := y :: ys) ▸ List.reverse_perm _)

def coefficient (xs : List (Part k m)) (z : Part k m) : ℕ :=
  atPart (accumulate (arrange xs)).data z

theorem coefficient_correct (xs : List (Part k m)) (z : Part k m) :
    coefficient xs z = product xs z :=
  ((accumulate_correct _).perm (arrange_perm xs)).2 z

/-- Save the first label as a final coefficient request. A second label
provides the seed. At most length minus two multiplications remain. -/
def degree (l : List (Part k m)) : ℕ :=
  match arrange l with
  | [] => if k*m = 0 then 1 else 0
  | x::xs => atPart (accumulate xs).data (dual x)

theorem degree_correct (l : List (Part k m)) : degree l = top l := by
  rw [degree,← top_perm (arrange_perm l)]
  split
  next e =>
    rw [e,← rectangle_coefficient (Slice.factor k m),Product.coefficient_correct]
    change _ = product [] (rectangle k m)
    rw [product_nil,size_rectangle]
  next x xs e => rw [e,(accumulate_correct xs).2,product,dual_dual]

theorem degree_eq (l : List (Part k m)) : degree l = Product.degree l :=
  (degree_correct l).trans (Product.degree_correct l).symm

end ThreePlane.Compute.LR.Product.Create
