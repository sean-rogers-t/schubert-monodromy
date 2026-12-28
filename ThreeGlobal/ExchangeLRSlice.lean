module

public import ThreeGlobal.ExchangeLRTangentBase
public import ThreeGlobal.ExchangeLRFlagsSquare
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Generic complex frames, arbitrary rank, and their prescribed Schubert cuts. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Slice

open Module ThreePlane.Frame ThreePlane.Duality ThreePlane.Bridge ThreePlane.Exchange
open Diag PairSystem
variable {ι κ : Type} {k n m : ℕ} {F : ι → Mat n n} {a : ι → Fin k → ℕ}

abbrev Plane (n : ℕ) := Submodule ℂ (Fin n → ℂ)

def «prefix» (B : Mat n n) (t : ℕ) : Plane n :=
  Submodule.span ℂ (B.col '' {j | j.val < t})

def cuts (F : ι → Mat n n) (a : ι → Fin k → ℕ) (m : ℕ) (H : Plane n) : Prop :=
  ∀ i j, j.val+1 ≤ finrank ℂ ↥(H ⊓ «prefix» (F i) (prescribedPivots m (a i) j))

def planes (F : ι → Mat n n) (a : ι → Fin k → ℕ) (m : ℕ) : Set (Plane n) :=
  {H | finrank ℂ H = k ∧ cuts F a m H}

def entries (F : ι → Mat n n) : ι × Fin n × Fin n → ℂ :=
  fun t => F t.1 t.2.2 t.2.1

theorem unit (h : Tangent.Free F) (i : ι) : IsUnit (F i).det := by
  apply isUnit_iff_ne_zero.mpr
  apply Realize.Spread.det_ne (K := ℚ)
  exact AlgebraicIndependent.comp h (fun e : Fin n × Fin n => (i,e.2,e.1))
    (by rintro ⟨a,b⟩ ⟨c,d⟩ eq; simpa [and_comm] using eq)

theorem degree [Fintype ι] (s : Shape a n m) (h : Tangent.Free F) :
    (planes F a m).Finite ∧ Nat.card ↥(planes F a m) = genericDegree ℚ n m a := by
  obtain ⟨c⟩ := Realize.square_exists (x := entries F) (K := ℚ) h
  let g := cellFrame (cellOver ℂ (Realize.coords c.y))
  obtain ⟨v,_⟩ := flag_equiv s c.f c.chart c.columns
  have flagEq (i : ι) (j : Fin k) :
      steps g a m i j = «prefix» (F i) (prescribedPivots m (a i) j) := by
    have le : prescribedPivots m (a i) j ≤ n := by
      have := s.size
      unfold prescribedPivots
      omega
    unfold steps g
    rw [c.flags i _ le,Realize.Spread.prefix_column]
    rfl
  have eq : planes F a m = solutions g a m := by
    ext H
    change (finrank ℂ H = k ∧ cuts F a m H) ↔ Solution g a m H
    refine and_congr Iff.rfl (forall_congr' fun i => forall_congr' fun j => ?_)
    rw [flagEq]
  rw [eq]
  have hf : Finite ↥(solutions (geometricCell ℚ ι n) a m) := (geometric_cell_finite ℚ s).1
  exact ⟨Set.finite_coe_iff.mp (Finite.of_equiv _ v),(Nat.card_congr v).symm⟩

def plus {α : Type} (u : α) (v : ι → α) : Option ι → α
  | none => u
  | some i => v i

def perm (π : Equiv.Perm (Fin n)) : Mat n n :=
  Matrix.of fun i j => if i = π j then 1 else 0

theorem mul_perm (π : Equiv.Perm (Fin n)) (G : Mat n n) (i j : Fin n) :
    (G * perm π) i j = G i (π j) := by
  simp [Matrix.mul_apply,perm]

end ThreePlane.Compute.LR.Slice
