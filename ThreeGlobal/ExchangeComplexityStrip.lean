module

public import ThreeGlobal.ExchangeLRHybridRun

/-!
# Sparse horizontal strips on one grade

Use the common keys of two lists to compute the incidence function of
an interval. Pairing adjacent integers halves the interval, with at most
one leftover singleton at each end. Point keys follow the unique path
toward the root. Keys of different levels are distinguished even when
their integer coordinates coincide.

Products of the one-dimensional lists give a disjoint box decomposition.
We count coincidences with multiplicities, so the identities apply to
the lists actually processed by the evaluator.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Dyadic

variable {α β : Type}

def mass (xs : List α) (f : α → ℕ) := (xs.map f).sum

theorem mass_nil (f : α → ℕ) : mass [] f = 0 := rfl

theorem mass_cons (x : α) (xs : List α) (f : α → ℕ) :
    mass (x :: xs) f = f x + mass xs f := by
  simp only [mass, List.map_cons, List.sum_cons]

theorem mass_append (xs ys : List α) (f : α → ℕ) :
    mass (xs ++ ys) f = mass xs f + mass ys f := by
  simp only [mass, List.map_append, List.sum_append]

theorem mass_add (xs : List α) (f g : α → ℕ) :
    mass xs (fun x => f x + g x) = mass xs f + mass xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [mass_cons, mass_cons, mass_cons, ih]
    omega

theorem mass_mul (xs : List α) (f : α → ℕ) (a : ℕ) :
    mass xs (fun x => f x * a) = mass xs f * a := by
  induction xs with
  | nil => simp only [mass_nil,zero_mul]
  | cons x xs ih => rw [mass_cons, mass_cons, ih, Nat.add_mul]

theorem mass_zero (xs : List α) (f : α → ℕ) (h : ∀ x ∈ xs, f x = 0) :
    mass xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [mass_cons, h x List.mem_cons_self,
      ih (fun t ht => h t (List.mem_cons_of_mem x ht)), zero_add]

theorem mass_swap (xs : List α) (ys : List β) (f : α → β → ℕ) :
    mass xs (fun x => mass ys (f x)) =
      mass ys (fun y => mass xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    rw [mass_nil]
    exact (mass_zero _ _ (fun _ _ => rfl)).symm
  | cons x xs ih =>
    simp only [mass_cons, mass_add, ih]

def cross (xs : List α) (ys : List (List α)) : List (List α) :=
  xs.flatMap fun x => ys.map (x :: ·)

theorem cross_length (xs : List α) (ys : List (List α)) :
    (cross xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [cross]
  | cons x xs ih =>
    rw [show cross (x :: xs) ys = ys.map (x :: ·) ++ cross xs ys by rfl,
      List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem mass_cross (xs : List α) (ys : List (List α)) (f : List α → ℕ) :
    mass (cross xs ys) f = mass xs fun x => mass ys fun y => f (x :: y) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [show cross (x :: xs) ys = ys.map (x :: ·) ++ cross xs ys by rfl,
      mass_append, ih, mass_cons]
    simp only [mass, List.map_map, Function.comp_def]

variable [DecidableEq α]

def common (xs ys : List α) :=
  mass xs fun x => mass ys fun y => if x = y then 1 else 0

theorem common_cross (xs ys : List α) (us vs : List (List α)) :
    common (cross xs us) (cross ys vs) = common xs ys * common us vs := by
  rw [common, mass_cross]
  simp only [mass_cross]
  have h (x : α) :
      (mass us fun u => mass ys fun y => mass vs fun v =>
        if x :: u = y :: v then 1 else 0) =
      (mass ys fun y => if x = y then 1 else 0) * common us vs := by
    rw [mass_swap us ys (fun u y => mass vs fun v =>
      if x :: u = y :: v then 1 else 0), ← mass_mul]
    apply congrArg (mass ys)
    funext y
    by_cases e : x = y
    · simp only [e, List.cons.injEq, true_and, ite_true, one_mul, common]
    rw [ite_eq_right e, zero_mul]
    apply mass_zero
    intro u _
    apply mass_zero
    intro v _
    simp only [List.cons.injEq, e, false_and, ite_false]
  simp only [h, mass_mul]
  rfl

abbrev Tile := ℕ × ℕ

/-- The fuel is also the level tag. -/
def path : ℕ → ℕ → List Tile
  | 0, _ => []
  | d+1, x => (d+1,x) :: path d (x/2)

def edge (p : Prop) [Decidable p] (d a : ℕ) : List Tile :=
  if p then [(d,a)] else []

/-- Canonical disjoint dyadic cover of the half-open interval [a,b). -/
def cover : ℕ → ℕ → ℕ → List Tile
  | 0, _, _ => []
  | d+1, a, b =>
    edge (a < b ∧ a % 2 = 1) (d+1) a ++
    (edge (a < b ∧ b % 2 = 1) (d+1) (b-1) ++ cover d ((a+1)/2) (b/2))

theorem path_length (d x : ℕ) : (path d x).length = d := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih => rw [path,List.length_cons,ih]

theorem cover_length (d a b : ℕ) : (cover d a b).length ≤ 2*d := by
  induction d generalizing a b with
  | zero => exact le_rfl
  | succ d ih =>
    rw [cover,List.length_append,List.length_append]
    have h := ih ((a+1)/2) (b/2)
    simp only [edge]
    split_ifs <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem path_level (d x : ℕ) (t : Tile) (ht : t ∈ path d x) : t.1 ≤ d := by
  induction d generalizing x with
  | zero => simp [path] at ht
  | succ d ih =>
    rw [path] at ht
    rcases List.mem_cons.mp ht with rfl | h
    · exact le_rfl
    exact Nat.le_succ_of_le (ih _ h)

theorem cover_level (d a b : ℕ) (t : Tile) (ht : t ∈ cover d a b) : t.1 ≤ d := by
  induction d generalizing a b with
  | zero => simp [cover] at ht
  | succ d ih =>
    have e (p : Prop) [Decidable p] (x : ℕ) (h : t ∈ edge p (d+1) x) : t.1 ≤ d+1 := by
      rw [edge] at h
      split at h
      · rw [List.mem_singleton.mp h]
      contradiction
    rw [cover] at ht
    rcases List.mem_append.mp ht with h | h
    · exact e _ _ h
    rcases List.mem_append.mp h with h | h
    · exact e _ _ h
    exact Nat.le_succ_of_le (ih _ _ h)

theorem common_append (xs ys zs : List α) :
    common xs (ys ++ zs) = common xs ys + common xs zs := by
  simp only [common, mass_append, mass_add]

theorem common_edge (p : Prop) [Decidable p] (d x a : ℕ) :
    common (path (d+1) x) (edge p (d+1) a) = if p ∧ x = a then 1 else 0 := by
  rw [common, path, mass_cons]
  have zero : (mass (path d (x/2)) fun t => mass (edge p (d+1) a) fun u =>
      if t = u then 1 else 0) = 0 := by
    apply mass_zero
    intro t ht
    apply mass_zero
    intro u hu
    rw [ite_eq_right]
    rintro rfl
    have le := path_level d _ _ ht
    rw [edge] at hu
    split at hu
    · rw [List.mem_singleton.mp hu] at le
      exact (Nat.not_succ_le_self d) le
    contradiction
  rw [zero, add_zero, edge]
  split <;> simp_all only [mass_cons,mass_nil,Prod.mk.injEq,true_and,false_and,
    ite_false,add_zero]

theorem common_interval (d x a b : ℕ) (hb : b < 2^d) :
    common (path d x) (cover d a b) = if a ≤ x ∧ x < b then 1 else 0 := by
  induction d generalizing x a b with
  | zero =>
    rw [pow_zero] at hb
    rw [ite_eq_right (by omega : ¬ (a ≤ x ∧ x < b))]
    rfl
  | succ d ih =>
    rw [cover,common_append,common_append,common_edge,common_edge]
    have rest : common (path (d+1) x) (cover d ((a+1)/2) (b/2)) =
        common (path d (x/2)) (cover d ((a+1)/2) (b/2)) := by
      rw [path,common,mass_cons,common]
      refine Eq.trans (congrArg (· + _) ?_) (zero_add _)
      apply mass_zero
      intro t ht
      rw [ite_eq_right]
      rintro rfl
      exact (Nat.not_succ_le_self d) (cover_level _ _ _ _ ht)
    rw [pow_succ] at hb
    rw [rest,ih _ _ _ (by omega)]
    split_ifs <;> omega

end ThreePlane.Compute.LR.Product.Dyadic
