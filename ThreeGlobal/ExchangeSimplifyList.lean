module

public import ThreeGlobal.ExchangeAlgorithmWrapNormalize

/-!
# Classifier identities on lists of labeled partitions

The output lists below have no trailing zeros. No label is removed, even
when its entire condition disappears. Extra rows in the original input
still have to pass validation before any transformation is applied.
-/

@[expose] public section
namespace ThreePlane.Exchange.Simplify

open ThreePlane.Frame ThreePlane.Compute ThreePlane.Duality Algorithm.Extension Wreath

variable {d k n m : ℕ} {a : Fin d → Fin k → ℕ} {l : Partitions}

theorem compute_congr {K I J : Type} [Field K] [CharZero K] [Fintype I] [Fintype J]
    [Encodable I] [Encodable J] {r s u v w z : ℕ} {A : I → Fin r → ℕ} {B : J → Fin s → ℕ}
    (a : Shape A u v) (b : Shape B w z) {e}
    (same : SameAction (geometricAction K u v A) (geometricAction K w z B) e) :
    compute a = compute b := by
  cases h : compute a with
  | none =>
    have hz := (compute_eq_none K a).mp h
    exact ((compute_eq_none K b).mpr ((Nat.card_congr e).symm.trans hz)).symm
  | some xs =>
    have g := ((compute_eq_some K a xs).mp h).1.transfer same
    exact ((compute_eq_some K b xs).mpr ⟨g,(incidence_tower_iff K b).mpr g⟩).symm

def write (a : Fin d → Fin k → ℕ) : Partitions :=
  (List.ofFn (fun i => List.ofFn (a i))).map trim

private theorem read_back (s : Shape a n m) :
    ValidInput k m (write a) ∧ Compute.classify k m (write a) = answer (compute s) := by
  have size := s.size
  subst n
  let l := List.ofFn (fun i => List.ofFn (a i))
  let e : Fin d ≃ Fin l.length := finCongr (by simp [l])
  have same (i : Fin d) : rows k l (e i) = a i := by
    funext j
    rw [rows,List.get_eq_getElem]
    simp [l,e,j.isLt]
  have t : Shape (rows k l) (k+m) m := by
    refine ⟨rfl,?_,?_,?_⟩
    · intro j
      obtain ⟨i,rfl⟩ := e.surjective j
      rw [same]
      exact s.rows i
    · intro j
      obtain ⟨i,rfl⟩ := e.surjective j
      rw [same]
      exact s.bound i
    rw [← s.area]
    exact (Fintype.sum_equiv e _ _ fun i => by rw [same]).symm
  have v : ValidInput k m l := by
    apply (validInput_iff ..).mpr
    refine ⟨fun p hp => ?_,t⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact (List.length_ofFn ..).le
  obtain ⟨_,act⟩ := relabel (AlgebraicClosure ℚ) s t e same
  have eq : Compute.classify k m (write a) = Compute.classify k m l := trim_eq v
  refine ⟨?_,?_⟩
  · by_contra bad
    obtain ⟨x,h⟩ := (classify_failure ..).mpr bad
    exact ((classify_failure ..).mp ⟨x,eq.symm.trans h⟩) v
  rw [eq,classify_valid v]
  exact congrArg answer (compute_congr s t act).symm

theorem write_valid (s : Shape a n m) : ValidInput k m (write a) := (read_back s).1

theorem classify_write (s : Shape a n m) :
    Compute.classify k m (write a) = answer (compute s) := (read_back s).2

def dual (k m : ℕ) (l : Partitions) : Partitions :=
  write (fun i => transpose m (rows k l i))

theorem dual_valid (v : ValidInput k m l) : ValidInput m k (dual k m l) :=
  write_valid (transpose_shape ((validInput_iff ..).mp v).2)

theorem classify_dual (v : ValidInput k m l) :
    Compute.classify m k (dual k m l) = Compute.classify k m l := by
  have s := ((validInput_iff ..).mp v).2
  have t := transpose_shape s
  obtain ⟨ψ,f,act⟩ := plane_duality ℚ s.size s.rows s.bound
  have same : SameAction (geometricAction ℚ (k+m) m (rows k l))
      (geometricAction ℚ (k+m) k (fun i => transpose m (rows k l i))) f := by
    refine ⟨fun σ => ⟨ψ σ,act σ⟩,fun τ => ?_⟩
    obtain ⟨σ,rfl⟩ := ψ.surjective τ
    exact ⟨σ,act σ⟩
  rw [dual,classify_write t,classify_valid v]
  exact congrArg answer (compute_congr s t same).symm

end ThreePlane.Exchange.Simplify
