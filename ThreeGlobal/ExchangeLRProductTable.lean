module

public import ThreeGlobal.ExchangeLRProductReachable

/-!
# The ordered multiplication algorithm

The fold invariant says that all required rows no longer pending
are correct. For the first pending row every dependency has strictly
smaller level, so it cannot appear among the pending rows. In this
way a finite traversal suffices, including when the rectangle is empty.

A single-row multiplier uses the horizontal-strip rule directly.
The outer fold retains only one vector between multiplications.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product

variable {k m : ℕ}

private theorem complete (F : Factor k m) {l : List (Part k m)} {v : State}
    (good : Correct v l) (y : Part k m) (T : Table) (todo : List (Part k m))
    (sorted : todo.Pairwise fun a b => level a ≤ level b)
    (bound : ∀ x ∈ todo, needed y x)
    (ready : ∀ w, needed y w → w ∉ todo → ∀ z, entry T w z = product (w :: l) z) :
    ∀ w, needed y w → ∀ z,
      entry (todo.foldl (record (parts k m) (states k m) v) T) w z = product (w :: l) z := by
  induction todo generalizing T with
  | nil => exact fun w hw => ready w hw (by simp)
  | cons x todo ih =>
    obtain ⟨least,sorted⟩ := List.pairwise_cons.mp sorted
    obtain ⟨hx,hl⟩ := bound x List.mem_cons_self
    have prev : ∀ w, level w < level x → size w ≤ size x → ∀ z,
        entry T w z = product (w :: l) z := by
      intro w lw sw
      apply ready w ⟨sw.trans hx, lw.le.trans hl⟩
      rintro h
      rcases List.mem_cons.mp h with rfl | h
      · exact lt_irrefl _ lw
      exact (least w h).not_gt lw
    rw [List.foldl_cons]
    apply ih _ sorted (fun u hu => bound u (List.mem_cons_of_mem x hu))
    intro w hw absent z
    by_cases e : x = w
    · subst w
      exact record_eq F good prev z
    rw [record_ne _ _ _ _ e]
    exact ready w hw (by simp [Ne.symm e, absent]) z

/-- Multiplication by an arbitrary Schubert label. -/
def multiply (xs : List (Part k m)) (S : Finset (Part k m)) (y : Part k m) (v : State) :
    State :=
  let b := size y + v.degree
  let data := if Row y then
      graded xs b (plan S v.degree (atPart v.data) (fun _ _ => 0) y)
    else
      let T := (schedule xs y).foldl (record xs S v) ∅
      atRow T y
  ⟨b,data⟩

theorem multiply_correct (F : Factor k m) {l : List (Part k m)} {v : State}
    (good : Correct v l) (y : Part k m) :
    Correct (multiply (parts k m) (states k m) y v) (y :: l) := by
  have ar : size y + v.degree = ((y :: l).map size).sum := by
    rw [good.1, List.map_cons, List.sum_cons]
  refine ⟨ar, ?_⟩
  intro z
  simp only [multiply]
  split
  next row =>
    apply graded_at_on ar _ z
    intro u hu
    rw [plan_eq _ _ _ _ _ _ hu.symm, update, dite_eq_left row, states_eq, add_row F l y u row]
    simp only [good.2]
  exact complete F good y ∅ _ (ordered (parts k m) y)
    (fun u hu => (mem_schedule y u).mp hu)
    (fun u hu absent => (absent ((mem_schedule y u).mpr hu)).elim)
    y ⟨le_rfl,le_rfl⟩ z

def unitState (xs : List (Part k m)) : State :=
  ⟨0,graded xs 0 (fun z => if size z = 0 then 1 else 0)⟩

theorem unit_correct : Correct (unitState (parts k m)) ([] : List (Part k m)) :=
  ⟨rfl,graded_at rfl (fun z => (product_nil z).symm)⟩

/-- Indexed implementation of the same multiplication. -/
def indexed (xs : List (Part k m)) (B : Buckets k m) (v : State) (y : Part k m) : State :=
  let b := size y + v.degree
  let data := if Row y then
      memo (bucket B b) (prepare B v.degree (atPart v.data) (fun _ _ => 0) y)
    else
      let T := (relevant B y (schedule xs y)).foldl (fill B v) ∅
      atRow T y
  ⟨b,data⟩

theorem indexed_eq :
    indexed (parts k m) (group (parts k m)) =
      fun v y => multiply (parts k m) (states k m) y v := by
  funext v y
  simp only [indexed,relevant_eq]
  simp only [bucket_group,prepare_eq,fill_eq,multiply,graded]

theorem Correct.perm {v : State} {l r : List (Part k m)} (h : Correct v l) (e : l.Perm r) :
    Correct v r :=
  ⟨h.1.trans (e.map size).sum_eq,fun z => (h.2 z).trans (top_perm (.cons _ e))⟩

/-- Largest weighted row sum below the top row first. The only property
needed in the proof is that every label is retained exactly once. -/
def arrange (l : List (Part k m)) : List (Part k m) :=
  l.mergeSort (fun x y => level y - size y ≤ level x - size x)

theorem arrange_perm (l : List (Part k m)) : (arrange l).Perm l := List.mergeSort_perm _ _

private theorem steps_correct (F : Factor k m) {l : List (Part k m)} {v : State}
    (h : Correct v l) (ys : List (Part k m)) :
    Correct (ys.foldl (fun u y => multiply (parts k m) (states k m) y u) v)
      (ys.reverse ++ l) := by
  induction ys generalizing l v with
  | nil => exact h
  | cons y ys ih =>
    rw [List.foldl_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (multiply_correct F h y)

/-- Seed with one coefficient, and fold over the remaining labels. -/
def accumulate : List (Part k m) → State
  | [] => seed (emptyPart k m)
  | [x] => seed x
  | x :: y :: ys =>
    let xs := parts k m
    (y :: ys).foldl (indexed xs (group xs)) (seed x)

theorem accumulate_correct (F : Factor k m) (l : List (Part k m)) :
    Correct (accumulate l) l := by
  match l with
  | [] => exact seed_empty
  | [x] => exact seed_correct F x
  | x :: y :: ys =>
    rw [accumulate]
    dsimp only
    rw [indexed_eq]
    have h := steps_correct F (seed_correct F x) (y :: ys)
    exact h.perm (List.reverse_cons (a := x) (as := y :: ys) ▸ List.reverse_perm _)

def run (l : List (Part k m)) : State := accumulate (arrange l)

theorem run_correct (F : Factor k m) (l : List (Part k m)) : Correct (run l) l :=
  (accumulate_correct F _).perm (arrange_perm l)

/-- All codimensions, including non-top products. -/
def coefficient (l : List (Part k m)) (z : Part k m) : ℕ := atPart (run l).data z

theorem coefficient_eq (F : Factor k m) (l : List (Part k m)) (z : Part k m) :
    coefficient l z = product l z :=
  (run_correct F l).2 z

def rectangle (k m : ℕ) : Part k m :=
  ofRows (fun _ => m) (fun _ _ _ => le_rfl) (fun _ => le_rfl)

theorem size_rectangle (k m : ℕ) : size (rectangle k m) = k*m := by
  change (∑ _i : Fin k, m) = k*m
  simp

theorem rectangle_of_size {x : Part k m} (ar : size x = k*m) : x = rectangle k m := by
  have eq : size x = size (rectangle k m) := ar.trans (size_rectangle _ _).symm
  apply get_injective
  funext i
  exact (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (g := get (rectangle k m)) (fun j _ => bound x j)).mp eq i (Finset.mem_univ _)

theorem rectangle_coefficient (F : Factor k m) (l : List (Part k m)) :
    coefficient l (rectangle k m) = top l := by
  rw [coefficient_eq F, top_sum F, Finset.sum_eq_single (rectangle k m)]
  · simp [size_rectangle]
  · intro x _ h
    rw [ite_eq_right (mt rectangle_of_size h), mul_zero]
  simp

/-- For a top coefficient one label can be held out. Its complement
is the requested output, saving one entire table multiplication. -/
def degree (l : List (Part k m)) : ℕ :=
  match arrange l with
  | [] => coefficient [] (rectangle k m)
  | x :: xs => atPart (accumulate xs).data (dual x)

theorem degree_eq (F : Factor k m) (l : List (Part k m)) : degree l = top l := by
  rw [degree, ← top_perm (arrange_perm l)]
  split
  next e => rw [e]; exact rectangle_coefficient F []
  next x xs e => rw [e,(accumulate_correct F xs).2, product, dual_dual]

end ThreePlane.Compute.LR.Product
