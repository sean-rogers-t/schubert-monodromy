module

public import Schubert.StaircaseMinor
public import Schubert.StaircaseFrames

@[expose] public section

/-!
# All frame columns and all tails as independent matrices

Rows run through the full flattened ambient coordinates. The first
column of the frame is recorded by none, all other columns by some.
-/

noncomputable section
namespace Schubert.Staircase
open FrameMap FrameInputs Intrinsic Reindex Matrix

variable {k m s : ℕ} {d : Fin s → ℕ}

def frameCode (y : Target ℂ (Fin k) (Fin m) d) (i : Fin s) :=
  (flatten k m).toLinearMap.comp (frame y i)

theorem fixed_range (y : Target ℂ (Fin k) (Fin m) d) (i : Fin s) :
    fixed y i = LinearMap.range (frameCode y i) :=
  (LinearMap.range_comp _ _).symm

def tailCode (y : Target ℂ (Fin k) (Fin m) d) (i : Fin s) :=
  (frameCode y i).comp (LinearMap.inr ℂ ℂ (Fin (d i) → ℂ))

def tail (y : Target ℂ (Fin k) (Fin m) d) (i : Fin s) :=
  LinearMap.range (tailCode y i)

theorem tail_le (y : Target ℂ (Fin k) (Fin m) d) (i : Fin s) :
    tail y i ≤ fixed y i := by
  rw [fixed_range]
  rintro _ ⟨t,rfl⟩
  exact ⟨(0,t),rfl⟩

def firstCol (y : Target ℂ (Fin k) (Fin m) d) (i : Fin s) := frameCode y i (1,0)

theorem firstCol_mem (y : Target ℂ (Fin k) (Fin m) d) (i : Fin s) :
    firstCol y i ∈ fixed y i := by
  rw [fixed_range]
  exact ⟨(1,0),rfl⟩

variable {a : Fin s → ℕ}

def loc (i : Fin s) : (Fin k ⊕ Fin m) × Option (Fin (Fintype.card (Fin m) - a i)) →
    TgtIdx (Fin k) (Fin m) a
  | (.inl r, none) => .inr (.inl (i,r))
  | (.inl r, some j) => .inr (.inr (.inl ⟨i,r,j⟩))
  | (.inr r, none) => .inl (i,r)
  | (.inr r, some j) => .inr (.inr (.inr ⟨i,r,j⟩))

private theorem loc_injective (i : Fin s) : Function.Injective (loc (k:=k) (m:=m) (a:=a) i) := by
  rintro ⟨(r|r),(_|j)⟩ ⟨(t|t),(_|l)⟩ h <;> simp_all [loc]

variable (y : Target ℂ (Fin k) (Fin m) (fun j => Fintype.card (Fin m) - a j)) (i : Fin s)

def frameMatrix : Matrix (Fin (k+m)) (Option (Fin (Fintype.card (Fin m) - a i))) ℂ :=
  Matrix.of fun r c => tEquiv (a:=a) y (loc (a:=a) i (finSumFinEquiv.symm r,c))

theorem independent_matrix (hy : AlgebraicIndependent ℚ (tEquiv (a:=a) y)) :
    AlgebraicIndependent ℚ (fun p : Fin (k+m) × Option (Fin (Fintype.card (Fin m) - a i)) => frameMatrix y i p.1 p.2) := by
  have h := hy.comp _ (loc_injective i)
  let u : Fin (k+m) × Option (Fin (Fintype.card (Fin m) - a i)) → (Fin k ⊕ Fin m) × Option (Fin (Fintype.card (Fin m) - a i)) :=
    fun p => (finSumFinEquiv.symm p.1,p.2)
  have inj : Function.Injective u := by
    intro p q h
    exact Prod.ext (finSumFinEquiv.symm.injective (congrArg Prod.fst h))
      (congrArg (fun z : (Fin k ⊕ Fin m) × Option (Fin (Fintype.card (Fin m) - a i)) => z.2) h)
  exact h.comp u inj

def tailMatrix : Matrix (Fin (k+m)) (Fin (Fintype.card (Fin m) - a i)) ℂ :=
  Matrix.of fun r j => frameMatrix y i r (some j)

theorem independent_tail (hy : AlgebraicIndependent ℚ (tEquiv (a:=a) y)) :
    AlgebraicIndependent ℚ (fun p : Fin (k+m) × Fin (Fintype.card (Fin m) - a i) => tailMatrix y i p.1 p.2) := by
  have inj : Function.Injective (fun p : Fin (k+m) × Fin (Fintype.card (Fin m) - a i) => (p.1,some p.2)) := by
    rintro ⟨r,j⟩ ⟨s,l⟩ h
    simpa using h
  have h := (independent_matrix y i hy).comp _ inj
  exact h

theorem frameMatrix_mul (c : ℂ) (u : Fin (Fintype.card (Fin m) - a i) → ℂ) :
    frameMatrix y i *ᵥ (fun p => Option.elim p c u) = frameCode y i (c,u) := by
  funext r
  rw [mulVec,dotProduct,Fintype.sum_option]
  change _ = flatten k m (frame y i (c,u)) r
  rw [frame_apply, flatten_apply]
  simp only [frameMatrix,of_apply]
  cases finSumFinEquiv.symm r with
  | inl j =>
    change y.2.1 i j * c + (∑ b, y.2.2.1 i j b * u b) = c * y.2.1 i j + _
    rw [mul_comm _ c]
    rfl
  | inr j =>
    change y.1 i j * c + (∑ b, y.2.2.2 i j b * u b) = c * y.1 i j + _
    rw [mul_comm _ c]
    rfl

theorem tailMatrix_mul (u : Fin (Fintype.card (Fin m) - a i) → ℂ) :
    tailMatrix y i *ᵥ u = tailCode y i u := by
  change _ = frameCode y i (0,u)
  rw [← frameMatrix_mul]
  funext r
  simp [mulVec,dotProduct,Fintype.sum_option,tailMatrix]

end Schubert.Staircase
