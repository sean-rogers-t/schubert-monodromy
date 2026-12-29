module

public import ThreeGlobal.ExchangeLRZeta

/-!
# All horizontal strips in one bottom-up sweep

Allow the bottom rows to move first. At row i its lower neighbor
already has its final value. Its upper neighbor still has its original
value, so interlacing there is automatic. The same predecessor updates
used by the ordinary zeta transform now compute the interlacing sum.
There is no restriction on the grades of the input vector.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Sweep

open ThreePlane.Compute.LR.Product.Range (prev prev_lt sorted sorted_mem sorted_order)
open ThreePlane.Compute.LR.Product.Range.Prev (below lower)

variable {k m : ℕ}

def Reach (r : ℕ) (x z : Part k m) : Prop :=
  across x z ∧ ∀ i : Fin k, i.val < r → get x i = get z i

instance (r : ℕ) (x z : Part k m) : Decidable (Reach r x z) := by
  unfold Reach
  infer_instance

private theorem prev_rows {i : Fin k} {z y : Part k m} (h : prev i z = some y) :
    get y i + 1 = get z i ∧ ∀ j, j ≠ i → get y j = get z j := by
  rw [prev] at h
  split at h
  next gap =>
    cases h
    rw [get_ofRows]
    constructor
    · rw [lower, ite_eq_left rfl]
      omega
    exact fun _ ne => ite_eq_right ne
  contradiction

private theorem keep {i : Fin k} {x z : Part k m} (g : Reach i.val x z)
    (eq : get x i = get z i) : Reach (i.val+1) x z := by
  refine ⟨g.1, ?_⟩
  intro j hj
  by_cases e : j = i
  · subst j; exact eq
  exact g.2 j (by omega)

theorem prev_some {i : Fin k} {z y : Part k m} (h : prev i z = some y) (x : Part k m) :
    Reach i.val x z ↔ Reach (i.val+1) x z ∨ Reach i.val x y := by
  obtain ⟨at_i, other⟩ := prev_rows h
  have inside (j : Fin k) : get y j ≤ get z j := by
    by_cases e : j = i
    · subst j; omega
    exact (other j e).le
  constructor
  · intro g
    rcases (g.1.1 i).eq_or_lt with e|lt
    · exact .inl (keep g e)
    right
    refine ⟨⟨?_,fun j hj => (inside _).trans (g.1.2 j hj)⟩,
      fun j hj => (g.2 j hj).trans (other j (by omega)).symm⟩
    intro j
    by_cases e : j = i
    · subst j; omega
    exact (g.1.1 j).trans_eq (other j e).symm
  rintro (g|g)
  · exact ⟨g.1,fun j hj => g.2 j (by omega)⟩
  have fixed (j : Fin k) (hj : j.val < i.val) : get x j = get z j :=
    (g.2 j hj).trans (other j (by omega))
  refine ⟨⟨fun j => (g.1.1 j).trans (inside j),?_⟩,fixed⟩
  intro j hj
  by_cases e : (⟨j.val+1,hj⟩ : Fin k) = i
  · have eq : j.val+1 = i.val := congrArg Fin.val e
    rw [fixed j (by omega)]
    exact mono z (Nat.le_succ _)
  rw [← other _ e]
  exact g.1.2 j hj

theorem prev_disjoint {i : Fin k} {z y : Part k m} (h : prev i z = some y) (x : Part k m) :
    ¬(Reach (i.val+1) x z ∧ Reach i.val x y) := by
  rintro ⟨a,b⟩
  have eq := a.2 i (Nat.lt_succ_self _)
  have le := b.1.1 i
  have at_i := (prev_rows h).1
  omega

theorem prev_none {i : Fin k} {z : Part k m} (h : prev i z = none) (x : Part k m) :
    Reach i.val x z ↔ Reach (i.val+1) x z := by
  have le : get z i ≤ below i z := by
    rw [prev] at h
    split at h
    · contradiction
    next gap => exact le_of_not_gt gap
  constructor
  · intro g
    refine keep g (le_antisymm (g.1.1 i) (le.trans ?_))
    rw [below]
    split
    next hj => exact g.1.2 i hj
    exact Nat.zero_le _
  exact fun g => ⟨g.1,fun j hj => g.2 j (by omega)⟩

def partialSum (f : Part k m → ℕ) (r : ℕ) (z : Part k m) :=
  ∑ x : Part k m, if Reach r x z then f x else 0

theorem start (f : Part k m → ℕ) (z : Part k m) : partialSum f k z = f z := by
  have e (x : Part k m) : Reach k x z ↔ x = z := by
    refine ⟨fun h => get_injective (funext fun i => h.2 i i.isLt),?_⟩
    rintro rfl
    exact ⟨⟨fun _ => le_rfl,fun _ _ => mono x (Nat.le_succ _)⟩,fun _ _ => rfl⟩
  simp [partialSum,e]

theorem finish (f : Part k m → ℕ) (z : Part k m) :
    partialSum f 0 z = ∑ x : Part k m, if across x z then f x else 0 := by
  have e (x : Part k m) : Reach 0 x z ↔ across x z :=
    ⟨fun h => h.1,fun h => ⟨h,fun i hi => (Nat.not_lt_zero _ hi).elim⟩⟩
  simp only [partialSum,e]

theorem update_eq (f : Part k m → ℕ) (i : Fin k) (z : Part k m) :
    partialSum f i.val z = partialSum f (i.val+1) z +
      match prev i z with
      | none => 0
      | some y => partialSum f i.val y := by
  cases h : prev i z with
  | none => simp only [Nat.add_zero,partialSum,prev_none h]
  | some y =>
    simp only [partialSum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e := prev_disjoint h x
    simp only [prev_some h]
    by_cases b : Reach (i.val+1) x z
    · simp [b,show ¬ Reach i.val x y from fun u => e ⟨b,u⟩]
    simp [b]

theorem fold_direct (f : Part k m → ℕ) (i : Fin k) (base : Vector)
    (base_ok : ∀ z, atPart base z = partialSum f (i.val+1) z)
    (xs : List (Part k m)) (out : Vector)
    (ordered : xs.Pairwise fun a b => ∀ j, prev j a ≠ some b)
    (ok : ∀ y : Part k m, y ∉ xs → atPart out y = partialSum f i.val y) :
    ∀ z : Part k m, atPart (xs.foldl (Range.insert base i) out) z = partialSum f i.val z := by
  induction xs generalizing out with
  | nil => exact fun z => ok z (by simp)
  | cons x xs ih =>
    obtain ⟨lo,rest⟩ := List.pairwise_cons.mp ordered
    rw [List.foldl_cons]
    apply ih _ rest
    intro z hz
    by_cases h : x = z
    · subst z
      rw [Range.insert]
      dsimp only
      rw [atPart,Std.HashMap.getD_insert,ite_eq_left (beq_iff_eq.mpr rfl),update_eq,base_ok]
      cases p : prev i x with
      | none => rfl
      | some y =>
        have n : y ∉ x :: xs := by
          intro hy
          rcases List.mem_cons.mp hy with rfl|a
          · exact lt_irrefl _ (prev_lt p)
          exact lo y a i p
        simp only [ok y n]
    · rw [Range.insert]
      dsimp only
      rw [atPart,Std.HashMap.getD_insert,ite_eq_right (fun e => h (key_injective (beq_iff_eq.mp e)))]
      exact ok z (by simp [Ne.symm h,hz])

def passes (xs : List (Part k m)) (base : Vector) : (n : ℕ) → n ≤ k → Vector
  | 0, _ => base
  | n+1, h =>
    let a := passes xs base n (Nat.le_of_succ_le h)
    xs.foldl (Range.insert a ⟨k-(n+1),by omega⟩) ∅

theorem passes_eq (I : Index k m) (f : Part k m → ℕ) (n : ℕ) (h : n ≤ k) (z : Part k m) :
    atPart (passes (sorted I) (memo I.items f) n h) z = partialSum f (k-n) z := by
  induction n generalizing z with
  | zero =>
    rw [passes,memo_at,ite_eq_left (show z ∈ I.items from sorted_mem I z),Nat.sub_zero,start]
  | succ n ih =>
    rw [passes]
    exact fold_direct f ⟨k-(n+1),by omega⟩ _ (fun u => by
      dsimp only
      rw [show k-(n+1)+1 = k-n by omega]
      exact ih _ u) _ ∅ (sorted_order I) (fun y a => (a (sorted_mem I y)).elim) z

@[noinline] def horizontal (I : Index k m) (f : Part k m → ℕ) : Vector :=
  passes (sorted I) (memo I.items f) k le_rfl

theorem horizontal_eq (I : Index k m) (f : Part k m → ℕ) (z : Part k m) :
    atPart (horizontal I f) z = ∑ x : Part k m, if across x z then f x else 0 := by
  rw [horizontal,passes_eq,Nat.sub_self,finish]

/-- One initialization visit and one visit per row on every partition. -/
def visits (I : Index k m) := I.items.length + k * (sorted I).length

theorem visits_eq (I : Index k m) : visits I = (k+1) * (k+m).choose k := by
  rw [visits,sorted,I.items_eq,parts_length,Nat.succ_mul,Nat.add_comm]

/-- One value request at initialization, one base lookup and at most
one predecessor lookup on each pass. The cost of f is separate. -/
def reads (I : Index k m) :=
  I.items.length + ∑ i : Fin k, ((sorted I).length +
    ((sorted I).filter fun z => (prev i z).isSome).length)

theorem reads_le (I : Index k m) : reads I ≤ (1+2*k) * (k+m).choose k := by
  unfold reads
  have h (i : Fin k) (_ : i ∈ (Finset.univ : Finset (Fin k))) :
      (sorted I).length + ((sorted I).filter fun z => (prev i z).isSome).length ≤
        2 * (sorted I).length := by
    rw [two_mul]
    exact Nat.add_le_add_left (List.length_filter_le ..) _
  apply (Nat.add_le_add_left (Finset.sum_le_sum h) _).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    sorted,I.items_eq,parts_length]
  exact le_of_eq (by ring)

end ThreePlane.Compute.LR.Product.Sweep
