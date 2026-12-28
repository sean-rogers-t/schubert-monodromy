module

public import ThreeGlobal.ExchangeJacobianCodeRank
public import ThreeGlobal.ProfileCentral

/-!
# Executable profile test for pairs of generic Schubert solutions

For each feasible list of intersection dimensions, the test checks the
integer Jacobian of the simultaneous change of bases. The output records
which central dimensions occur, with no multiplicities.
-/

@[expose] public section
namespace ThreePlane.Compute.Jacobian

open ThreePlane.Pair ThreePlane.Frame ThreePlane.Profile MvPolynomial

variable {ι : Type} {n m : ℕ}

def basis (v : ArmVertex ι n) :
    Matrix (Fin (armDim v)) (Fin (armDim v)) (Expr (Vars ι n)) :=
  Matrix.of fun i j => .par (.inl ⟨v,i,j⟩)

variable (h : ι → Fin (n+1) → ℕ) (k : ℕ) (d : ArmVertex ι n → ℕ)

def supported (b : ArmArrow ι n) :
    Matrix (Fin (armDim (armTarget b))) (Fin (armDim (armSource b))) (Expr (Vars ι n)) :=
  Matrix.of fun i j => if Allowed h k d ⟨b,i,j⟩ then .par (.inr ⟨b,i,j⟩) else 0

/-- A term for every coordinate of the swept representation. -/
def sweep (t : Entry ι n) : Expr (Vars ι n) :=
  product (product (basis (armTarget t.1)) (supported h k d t.1))
    (adj (basis (armSource t.1))) t.2.1 t.2.2

section
variable {R : Type} [CommRing R] (x : Vars ι n → R) (y : Empty → R)

@[simp] theorem map_basis (v : ArmVertex ι n) :
    (basis v).map (Term.eval x y) = vertexMatrix x v := rfl

@[simp] theorem map_supported (b : ArmArrow ι n) :
    (supported h k d b).map (Term.eval x y) = sparseMatrix h k d x b := by
  ext i j
  by_cases ha : Allowed h k d ⟨b,i,j⟩ <;> simp [supported, sparseMatrix, ha]

theorem eval_sweep (t : Entry ι n) :
    (sweep h k d t).eval x y = sweepMatrix h k d x t.1 t.2.1 t.2.2 := by
  change ((product (product (basis (armTarget t.1)) (supported h k d t.1))
    (adj (basis (armSource t.1)))).map (Term.eval x y)) t.2.1 t.2.2 = _
  rw [map_product, map_product, map_adj, map_basis, map_basis, map_supported, sweepMatrix]

end

variable [Fintype ι] [Encodable ι] [DecidableEq ι]

/-- The bounded Boolean Jacobian test on a single proposed dimension vector. -/
def passes : Bool :=
  decide (∀ v, d v ≤ armRank h k v ∧ armRank h k v + (armRank h k v - d v) ≤ armDim v) &&
    rowFull (matrix (sweep h k d))

theorem passes_iff : passes h k d = true ↔ Pass h k d := by
  rw [passes, Bool.and_eq_true, decide_eq_true_eq, rowFull_eq, full_matrix_iff ℚ,
    pass_iff_test ℚ, Test]
  simp only [eval_sweep]
  rfl

variable {k} {a : ι → Fin k → ℕ}

/-- A profile needs only the central value and the marked steps of each arm. -/
def markedTest (s : Shape a n m) (t : ℕ) (z : ι → Fin k → Fin (t+1)) : Bool :=
  passes (heights s) k (expandMarks s (t, fun i j => (z i j).val))

/-- The only possible diagonal profile. -/
def diagonal (s : Shape a n m) : Bool :=
  markedTest s k (fun _ j => j.succ)

variable (s : Shape a n m)

omit [Encodable ι] [DecidableEq ι] in
include s in
private theorem marked_bound (P Q : ↥(solutions (geometricCell ℚ ι n) a m)) (i : ι) (j : Fin k) :
    (profile P Q).2 i j ≤ j.val + 1 := by
  have hp := (pass_iff ℚ s _).mpr ⟨P,Q,rfl⟩
  have le := (hp.1 (some (i, mark s i j))).1
  simpa only [expandMarks, armRank, heights, count_mark (mark_strict s i),
    Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta] using le

theorem markedTest_iff (t : ℕ) : (∃ z, markedTest s t z = true) ↔ t ∈ centers s := by
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨_,(passes_iff ..).mp hz,rfl⟩
  intro ht
  obtain ⟨P,Q,rfl⟩ := (centers_iff ℚ s t).mp ht
  have hle (i : ι) (j : Fin k) : (profile P Q).2 i j ≤ (profile P Q).1 :=
    Submodule.finrank_mono inf_le_left
  let z := fun i j => (⟨(profile P Q).2 i j,
    Nat.lt_succ_of_le (hle i j)⟩ : Fin ((profile P Q).1 + 1))
  exact ⟨z,(passes_iff ..).mpr ((pass_iff ℚ s _).mpr ⟨P,Q,rfl⟩)⟩

theorem diagonal_iff : diagonal s = true ↔ k ∈ centers s := by
  refine ⟨fun e => (markedTest_iff s _).mp ⟨_,e⟩,?_⟩
  intro ht
  obtain ⟨P,_,_⟩ := (centers_iff ℚ s k).mp ht
  apply (passes_iff ..).mpr
  apply (pass_iff ℚ s _).mpr
  refine ⟨P,P,congrArg (expandMarks s) (Prod.ext ((first_eq_iff P P).mpr rfl).symm ?_)⟩
  funext i j
  apply le_antisymm _ (marked_bound s P P i j)
  change j.val + 1 ≤ (profile P P).2 i j
  change _ ≤ Module.finrank _ ↥((P.val ⊓ P.val) ⊓ steps _ a m i j)
  rw [inf_idem]
  exact P.property.2 i j

/-- First test the diagonal. If it is present, the gap theorem excludes
dimension `k-1`. At a remaining dimension `t`, every marked intersection
is a subspace of the central intersection and thus has dimension at most `t`. -/
def values : Finset ℕ :=
  if diagonal s then
    insert k ((Finset.Ico (k-m) (k-1)).filter fun t => ∃ z, markedTest s t z = true)
  else ∅

theorem mem_values (t : ℕ) : t ∈ values s ↔ t ∈ centers s := by
  unfold values
  split
  next yes =>
    have hk := (diagonal_iff s).mp yes
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico, markedTest_iff]
    refine ⟨fun h => h.elim (fun e => e ▸ hk) And.right, fun ht => ?_⟩
    rcases (centers_bounds s ht).2.eq_or_lt with e | lt
    · exact .inl e
    have := centers_gap s ht hk lt
    exact .inr ⟨⟨(centers_bounds s ht).1,by omega⟩,ht⟩
  next no =>
    refine iff_of_false (Finset.notMem_empty t) (fun ht => no ((diagonal_iff s).mpr ?_))
    obtain ⟨P,_,_⟩ := (centers_iff ℚ s t).mp ht
    exact (centers_iff ℚ s k).mpr ⟨P,P,(first_eq_iff _ _).mpr rfl⟩

theorem values_eq (s : Shape a n m) : values s = centerValues s := by
  ext t
  rw [mem_values, mem_centerValues]

theorem mem_values_iff (K : Type) [Field K] [CharZero K] (s : Shape a n m) (t : ℕ) :
    t ∈ values s ↔
      ∃ P Q : ↥(solutions (geometricCell K ι n) a m), (profile P Q).1 = t :=
  (mem_values s t).trans (centers_iff K s t)

end ThreePlane.Compute.Jacobian
