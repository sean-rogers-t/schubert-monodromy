module

public import ThreeGlobal.ExchangeLRProductLayers
public import Std.Data.HashSet.Lemmas

/-!
# Removing unused rows

Scan the schedule backwards, starting with a request for the final
row only. When a requested row is reached, retain it and request all
of its input rows. Agreement at the requested keys is an invariant
of the forward scan. This pruning preserves the output even for an
arbitrary initial table and arbitrary schedule.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product

variable {k m : ℕ}

abbrev Requests := Std.HashSet (List ℕ)

def request (xs : List (Part k m)) (U : Requests) : Requests :=
  xs.foldr (fun w V => V.insert (key w)) U

theorem request_old (xs : List (Part k m)) (U : Requests) {j : List ℕ} (h : j ∈ U) :
    j ∈ request xs U := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    change j ∈ (request xs U).insert (key x)
    simp [ih]

theorem requested {xs : List (Part k m)} {x : Part k m} (U : Requests) (h : x ∈ xs) :
    key x ∈ request xs U := by
  induction xs with
  | nil => contradiction
  | cons w ws ih =>
    change key x ∈ (request ws U).insert (key w)
    rcases List.mem_cons.mp h with rfl | h
    · simp
    simp [ih h]

def demand (B : Buckets k m) (x : Part k m) (U : Requests) : Requests :=
  if h : Row x then U else
    request ((bucket B (size x)).filter fun w => alternatives x h w)
      (U.insert (key (cut x (last x h))))

theorem demand_old (B : Buckets k m) (x : Part k m) (U : Requests) {j : List ℕ}
    (h : j ∈ U) : j ∈ demand B x U := by
  rw [demand]
  split
  · exact h
  exact request_old _ _ (by simp [h])

def prune (B : Buckets k m) (U : Requests) (xs : List (Part k m)) :
    Requests × List (Part k m) :=
  xs.foldr (fun x q =>
    if key x ∈ q.1 then (demand B x q.1, x :: q.2) else q) (U,[])

theorem prune_cons (B : Buckets k m) (U : Requests) (x : Part k m) (xs : List (Part k m)) :
    prune B U (x :: xs) =
      if key x ∈ (prune B U xs).1 then
        (demand B x (prune B U xs).1, x :: (prune B U xs).2)
      else prune B U xs := rfl

theorem prune_sublist (B : Buckets k m) (U : Requests) (xs : List (Part k m)) :
    (prune B U xs).2.Sublist xs := by
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    rw [prune_cons]
    split
    · exact ih.cons_cons x
    exact ih.cons x

def Agree (k m : ℕ) (U : Requests) (T T' : Table) : Prop :=
  ∀ w : Part k m, key w ∈ U → atRow T w = atRow T' w

private theorem prepare_agree (B : Buckets k m) (v : State) (U : Requests)
    (x : Part k m) {T T' : Table} (h : Agree k m (demand B x U) T T') :
    prepare B v.degree (atPart v.data) (entry T) x =
      prepare B v.degree (atPart v.data) (entry T') x := by
  rw [prepare,prepare]
  split
  · rfl
  next hx =>
    rw [demand,dite_eq_right hx] at h
    let p := cut x (last x hx)
    let other := (bucket B (size x)).filter fun w => alternatives x hx w
    have ep : entry T p = entry T' p :=
      congrArg atPart (h p (request_old other _ (by simp [p])))
    funext z
    have eo : (other.map fun w => entry T w z) = other.map fun w => entry T' w z := by
      refine List.map_congr_left fun w hw => ?_
      exact congrArg (fun r => atPart r z) (h w (requested _ hw))
    dsimp only [p,other] at ep eo ⊢
    rw [ep,eo]

private theorem fill_other (B : Buckets k m) (v : State) (T : Table)
    {x w : Part k m} (ne : x ≠ w) : atRow (fill B v T x) w = atRow T w := by
  simp only [atRow,fill,Std.HashMap.getD_insert,beq_iff_eq,ite_eq_right (key_injective.ne ne)]

theorem fill_agree (B : Buckets k m) (v : State) (U : Requests)
    (x : Part k m) {T T' : Table} (h : Agree k m (demand B x U) T T') :
    Agree k m U (fill B v T x) (fill B v T' x) := by
  intro w hw
  by_cases e : x = w
  · subst w
    simp only [atRow,fill,Std.HashMap.getD_insert_self,prepare_agree B v U x h]
  rw [fill_other B v T e,fill_other B v T' e]
  exact h w (demand_old B x U hw)

theorem prune_agree (B : Buckets k m) (v : State) (U : Requests) (xs : List (Part k m))
    {T T' : Table} (h : Agree k m (prune B U xs).1 T T') :
    Agree k m U ((prune B U xs).2.foldl (fill B v) T) (xs.foldl (fill B v) T') := by
  induction xs generalizing T T' with
  | nil => exact h
  | cons x xs ih =>
    rw [prune_cons] at h ⊢
    by_cases hx : key x ∈ (prune B U xs).1
    · rw [ite_eq_left hx] at h ⊢
      exact ih (fill_agree B v _ _ h)
    rw [ite_eq_right hx] at h ⊢
    rw [List.foldl_cons]
    apply ih
    intro w hw
    have e : x ≠ w := fun e => hx (e.symm ▸ hw)
    rw [fill_other B v T' e]
    exact h w hw

def relevant (B : Buckets k m) (y : Part k m) (xs : List (Part k m)) :=
  (prune B ((∅ : Requests).insert (key y)) xs).2

theorem relevant_eq (B : Buckets k m) (v : State) (y : Part k m)
    (xs : List (Part k m)) (T : Table) :
    atRow ((relevant B y xs).foldl (fill B v) T) y = atRow (xs.foldl (fill B v) T) y :=
  prune_agree B v ((∅ : Requests).insert (key y)) xs
    (T := T) (T' := T) (fun _ _ => rfl) y (by simp)

theorem relevant_sublist (B : Buckets k m) (y : Part k m) (xs : List (Part k m)) :
    (relevant B y xs).Sublist xs :=
  prune_sublist B _ xs

end ThreePlane.Compute.LR.Product
