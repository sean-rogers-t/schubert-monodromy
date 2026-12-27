module

public import ThreeGlobal.ProfileFree
public import ThreeGlobal.ProfileJacobianMinor
public import ThreeGlobal.ProfileConsequences
public import ThreeGlobal.ProfileEuler

/-!
# An integer test for the intersection dimensions of pairs

Form the simultaneous change-of-basis polynomials over the integers.
A proposed profile passes the test when it has feasible dimensions
and some full Jacobian minor is nonzero. The test works over every
characteristic-zero field. All admissible dimensions are at most the
ambient dimension, so they can be enumerated using finite types.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile

open ThreePlane.Pair ThreePlane.Frame MvPolynomial

variable {ι : Type} {k n m : ℕ} {a : ι → Fin k → ℕ}

/-- The arrow entries before extending coefficients to any field. -/
def integralTemplate (h : ι → Fin (n+1) → ℕ) (k : ℕ) (d : ArmVertex ι n → ℕ)
    (t : Entry ι n) : MvPolynomial (Vars ι n) ℤ :=
  sweepMatrix h k d X t.1 t.2.1 t.2.2

theorem map_integralTemplate (K : Type) [Field K]
    (h : ι → Fin (n+1) → ℕ) (k : ℕ) (d : ArmVertex ι n → ℕ) :
    (fun t => MvPolynomial.map (Int.castRingHom K) (integralTemplate h k d t)) =
      template K h k d := by
  let f : MvPolynomial (Vars ι n) ℤ →+* MvPolynomial (Vars ι n) K :=
    MvPolynomial.map (Int.castRingHom K)
  have he : f ∘ X = X := funext (MvPolynomial.map_X _)
  funext t
  change ((sweepMatrix h k d X t.1).map f) t.2.1 t.2.2 = _
  rw [sweepMatrix_map, he]
  rfl

variable [Fintype ι]

open scoped Classical in
/-- The test for the full list of vertex dimensions. It uses one integer
polynomial determinant per choice of Jacobian columns. -/
def Pass (h : ι → Fin (n+1) → ℕ) (k : ℕ) (d : ArmVertex ι n → ℕ) : Prop :=
  Feasible h k d ∧ ∃ c : Entry ι n → Vars ι n, jacobianMinor (integralTemplate h k d) c ≠ 0

/-- Converting the determinant test to algebraic independence works
uniformly over every characteristic-zero field. -/
theorem pass_iff_test (K : Type) [Field K] [CharZero K]
    (h : ι → Fin (n+1) → ℕ) (k : ℕ) (d : ArmVertex ι n → ℕ) :
    Pass h k d ↔ Test K h k d := by
  classical
  rw [Pass, Test, ← map_integralTemplate,
    algebraicIndependent_map_iff_jacobianMinor _ Int.cast_injective]

/-- The integer test detects exactly the expanded profiles of pairs
of geometric solutions, including diagonal pairs. -/
theorem pass_iff (K : Type) [Field K] [CharZero K] (s : Shape a n m)
    (d : ArmVertex ι n → ℕ) :
    Pass (heights s) k d ↔
      ∃ P Q : ↥(solutions (geometricCell K ι n) a m), d = expandMarks s (profile P Q) :=
  (pass_iff_test K _ _ _).trans (test_iff K s d)

/-- All possible intersection dimensions at the central vertex. -/
def centers (s : Shape a n m) : Set ℕ :=
  {t | ∃ d : ArmVertex ι n → ℕ, Pass (heights s) k d ∧ d none = t}

theorem Pass.le {h : ι → Fin (n+1) → ℕ} {d : ArmVertex ι n → ℕ}
    (p : Pass h k d) (v : ArmVertex ι n) : d v ≤ n := by
  have hv : armDim v ≤ n := by
    rcases v with _ | ⟨i,j⟩
    · exact le_rfl
    · exact Nat.le_of_lt_succ j.isLt
  obtain ⟨hd,hr⟩ := p.1 v
  omega

/-- Only finite choices are needed for the dimension function and the
column indices of the determinant. -/
theorem bounded_iff (s : Shape a n m) (t : ℕ) :
    t ∈ centers s ↔ ∃ d : ArmVertex ι n → Fin (n+1),
      Pass (heights s) k (fun v => (d v).val) ∧ (d none).val = t := by
  constructor
  · rintro ⟨d,p,ht⟩
    exact ⟨fun v => ⟨d v,Nat.lt_succ_of_le (p.le v)⟩,p,ht⟩
  · rintro ⟨d,p,ht⟩
    exact ⟨fun v => (d v).val,p,ht⟩

/-- The bounded list of central dimensions as a finite set. Filter all
dimension vectors by the integer test and retain their central values. -/
def centerValues [DecidableEq ι] (s : Shape a n m) : Finset ℕ := by
  let : DecidableEq (Vars ι n) := inferInstance
  let : DecidableEq (MvPolynomial (Vars ι n) ℤ) := inferInstance
  let : Fintype (Entry ι n → Vars ι n) := inferInstance
  let ok := fun d : ArmVertex ι n → Fin (n+1) => Pass (heights s) k (fun v => (d v).val)
  let : DecidablePred ok := by
    intro d
    unfold ok Pass Feasible
    infer_instance
  exact (Finset.univ.filter ok).image (fun d => (d none).val)

theorem mem_centerValues [DecidableEq ι] (s : Shape a n m) (t : ℕ) :
    t ∈ centerValues s ↔ t ∈ centers s := by
  rw [bounded_iff]
  simp only [centerValues, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

theorem centers_iff (K : Type) [Field K] [CharZero K] (s : Shape a n m) (t : ℕ) :
    t ∈ centers s ↔
      ∃ P Q : ↥(solutions (geometricCell K ι n) a m), (profile P Q).1 = t := by
  constructor
  · rintro ⟨d,p,ht⟩
    obtain ⟨P,Q,rfl⟩ := (pass_iff K s d).mp p
    exact ⟨P,Q,ht⟩
  · rintro ⟨P,Q,ht⟩
    exact ⟨_,(pass_iff K s _).mpr ⟨P,Q,rfl⟩,ht⟩

/-- The diagonal gives an integer test for positivity. -/
theorem top_mem_centers_iff (K : Type) [Field K] [CharZero K] (s : Shape a n m) :
    k ∈ centers s ↔ ∃ P, Solution (geometricCell K ι n) a m P := by
  rw [centers_iff K]
  constructor
  · rintro ⟨P,_,_⟩
    exact ⟨P.val,P.property⟩
  · rintro ⟨P,hp⟩
    exact ⟨⟨P,hp⟩,⟨P,hp⟩,(first_eq_iff _ _).mpr rfl⟩

end ThreePlane.Profile
