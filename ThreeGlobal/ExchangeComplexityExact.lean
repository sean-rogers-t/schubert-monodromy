module

public import ThreeGlobal.ExchangeComplexityExactPass
public import ThreeGlobal.ExchangeComplexityLookup

/-!
# All structure constants by exact height

For each seed, only the empty multiplier is initialized. Every other
multiplier gets one permanent row when its last positive part is reached.
Only its possible output grade is stored, with zero as the default elsewhere.

For P partitions and W the partition count with one fewer available row,
the forward and inverse sweeps cost at most 2kPW visits per seed. Projecting
the final rows, including the singleton seed, costs at most PW. As with
the full grid, these counts exclude indexing, sorting and hash operations.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Atlas.Exact

variable {k m : ℕ} {x : Part k m} {r : Fin k}

/-- Record just the homogeneous output grade of each new multiplier. -/
def project (I : Index k m) (x : Part k m) (r : Fin k) (S : Table) (y : Part k m) :=
  let zs := bucket I.layers (size y + size x)
  (memo zs (atPart (atRow S (cut y r))),zs.length)

def extend (I : Index k m) (x : Part k m) (r : Fin k) (acc : Table × ℕ) :=
  let S := transport I r acc.1
  fill (band I (r.val+1)) (project I x r S.1) (acc.1,acc.2 + S.2)

theorem extend_eq (I : Index k m) {acc : Table × ℕ} (knew : Known x r.val acc.1) :
    Known x (r.val+1) (extend I x r acc).1 := by
  intro y hy z
  rw [entry,extend,fill_read]
  by_cases h : below (r.val+1) y
  · rw [ite_eq_right (fun mem => ((in_band I).mp mem).2 h)]
    exact knew y (below_succ.mp h) z
  rw [ite_eq_left ((in_band I).mpr ⟨hy,h⟩),project]
  dsimp only
  simp only [memo_at,mem_bucket]
  split
  next grade => exact transport_eq I knew h (fun j hj => hy j hj) grade
  next ne => exact (Nat.eq_zero_of_not_pos (fun t => ne (binary_area t))).symm

theorem extend_cost (I : Index k m) (x : Part k m) (r : Fin k) (acc : Table × ℕ) :
    (extend I x r acc).2 ≤
      acc.2 + (band I r.val).length * (2*k*(k+m).choose k) +
        (band I (r.val+1)).length * Hybrid.width k m := by
  apply (fill_cost _ _ _ (b := Hybrid.width k m) ?_).trans
  · exact Nat.add_le_add_right (Nat.add_le_add_left (transport_cost ..) _) _
  intro y
  unfold project
  dsimp only
  rw [I.layers_eq,I.items_eq]
  exact Hybrid.layer_bound ..

def rows (I : Index k m) (x : Part k m) : (a : ℕ) → a ≤ k → Table × ℕ
  | 0, _ => ((∅ : Table).insert (key (emptyPart k m)) (seed x).data,1)
  | a+1, h => extend I x ⟨a,h⟩ (rows I x a (Nat.le_of_succ_le h))

theorem rows_eq (I : Index k m) (x : Part k m) (a : ℕ) (ha : a ≤ k) :
    Known x a (rows I x a ha).1 := by
  induction a with
  | zero =>
    intro y hy z
    have h : y = emptyPart k m := get_injective (funext fun i => hy i (Nat.zero_le _))
    rw [h,binary_comm,binary_empty,entry,atRow,rows]
    dsimp only
    rw [Std.HashMap.getD_insert_self,seed_at]
  | succ a ih => exact extend_eq (r := ⟨a,ha⟩) I (ih (Nat.le_of_succ_le ha))

/-- Charge the shorter bands for transport and the completed bands for
projection. The initial table holds only one nonzero cell. -/
theorem rows_cost (I : Index k m) (x : Part k m) (a : ℕ) (ha : a ≤ k) :
    (rows I x a ha).2 ≤ prior I a * (2*k*(k+m).choose k) +
      prior I (a+1) * Hybrid.width k m := by
  induction a with
  | zero =>
    apply le_trans _ (Nat.le_add_left ..)
    have pos : 0 < prior I 1 := by
      apply List.length_pos_of_mem (a := emptyPart k m)
      refine List.mem_filter.mpr ⟨by rw [I.items_eq]; exact mem_parts _,?_⟩
      exact decide_eq_true (below_succ.mpr fun _ _ => rfl)
    exact Nat.mul_pos pos (Nat.choose_pos (Nat.le_add_right ..))
  | succ a ih =>
    rw [rows]
    apply (extend_cost ..).trans
    apply (Nat.add_le_add_right (Nat.add_le_add_right (ih (Nat.le_of_succ_le ha)) _) _).trans_eq
    dsimp only
    rw [prior_succ I (a+1),prior_succ I a]
    ring

def multiplier (k : ℕ) := 2*k+1

theorem seed_cost (I : Index k m) (x : Part k m) :
    (rows I x k le_rfl).2 ≤ multiplier k * (k+m).choose k * Hybrid.width k m := by
  apply (rows_cost ..).trans
  rw [prior_all]
  apply (Nat.add_le_add_right (Nat.mul_le_mul_right _ (prior_le I)) _).trans_eq
  unfold multiplier
  ring

@[noinline] def build (I : Index k m) : Tensor × ℕ :=
  tab I.items fun x => rows I x k le_rfl

theorem tensor (I : Index k m) :
    (∀ x y z : Part k m, coeff (build I).1 x y z = binary x y z) ∧
      (build I).2 ≤ multiplier k * (k+m).choose k ^ 2 * Hybrid.width k m := by
  constructor
  · intro x y z
    rw [coeff,build,stored,binary_comm]
    exact rows_eq I x k le_rfl y (fun i hi => (i.isLt.not_ge hi).elim) z
  exact (visits I (fun x => rows I x k le_rfl) (seed_cost I)).trans_eq (by ring)

/-- Single-query specification, preserving the original lookup order and immediate
branches. For compiled sharing across queries use `prep`. -/
@[noinline] def step (I : Thunk (Index k m)) : DP.Trans k m :=
  read I (Thunk.mk fun _ => build I.get)

theorem step_eq (I : Thunk (Index k m)) : step I = transition := by
  rw [← Atlas.step_eq I]
  funext x y
  rw [step,Atlas.step,read,read]
  cases immediate x y with
  | some => rfl
  | none =>
    change (bucket I.get.layers (size x + size y)).filter
      (fun z => 0 < coeff (build I.get).1 x y z) =
      (bucket I.get.layers (size x + size y)).filter
      (fun z => 0 < coeff (Atlas.build I.get).1 x y z)
    simp only [(tensor I.get).1,(Atlas.tensor I.get).1]

/-- Package the shared tensor thunk outside the query function. -/
@[noinline] def prep (I : Thunk (Index k m)) : Packed.Next k m :=
  ⟨read I (Thunk.mk fun _ => build I.get)⟩

def kernel : Packed.Kernel where
  step := prep
  degree := Score.Dyadic.degree
  step_eq := step_eq
  degree_eq := Score.Dyadic.degree_eq

end ThreePlane.Compute.LR.Product.Atlas.Exact
