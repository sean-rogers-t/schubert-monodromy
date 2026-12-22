module

public import Schubert.ChartInputs
public import Schubert.FrameMap

@[expose] public section

/-!
# The input subspaces of the moving frames

The first column in the moving frame differs from the graph mark by a
combination of the remaining columns. Changing (c,t) to (c,t + c • l)
therefore gives exactly the chart parametrization of the same input.
-/

noncomputable section
namespace Schubert.FrameInputs

open Matrix Framed FrameMap ChartInputs

variable {K α β ι : Type*} [Field K] {d : ι → ℕ}

/-- Combine a target frame's columns in the ambient product space. -/
def frame (F : Target K α β d) (i : ι) :
    (K × (Fin (d i) → K)) →ₗ[K] ((α → K) × (β → K)) :=
  ((LinearMap.toSpanSingleton K _ (F.2.1 i)).coprod (F.2.2.1 i).mulVecLin).prod
    ((LinearMap.toSpanSingleton K _ (F.1 i)).coprod (F.2.2.2 i).mulVecLin)

theorem frame_apply (F : Target K α β d) (i : ι) (c : K) (t : Fin (d i) → K) :
    frame F i (c, t) =
      (c • F.2.1 i + F.2.2.1 i *ᵥ t, c • F.1 i + F.2.2.2 i *ᵥ t) := rfl

variable [Fintype β] [DecidableEq β] {a : ι → ℕ}

/-- Columns of the projected input are the rows of the equation matrix. -/
def rows (N : Equations K ι β a) (i : ι) :
    Matrix β (Fin (Fintype.card β - a i)) K :=
  Matrix.of fun r j ↦ N i (Pi.single r 1) j

theorem T_eq (N : Equations K ι β a)
    (B : ∀ i, Matrix β (Fin (Fintype.card β - a i)) K)
    (hb : ∀ i r j, B i r j = N i (Pi.single r 1) j) (i : ι) :
    T N i = (B i).mulVecLin := by
  apply LinearMap.ext
  intro t
  funext r
  simp only [T, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hb]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

variable [Fintype α] (v : ι → α → K) (N : Equations K ι β a) (X : Matrix β α K)
  (l : ∀ i, Fin (Fintype.card β - a i) → K)
  (G : ∀ i, Matrix α (Fin (Fintype.card β - a i)) K)
  (B : ∀ i, Matrix β (Fin (Fintype.card β - a i)) K)

/-- The precise coefficient change from the moving frame to the chart. -/
theorem shift (hb : ∀ i r j, B i r j = N i (Pi.single r 1) j)
    (i : ι) (c : K) (t : Fin (Fintype.card β - a i) → K) :
    frame (forget (d := fun i ↦ Fintype.card β - a i) ((X, l), v, G, B)) i (c, t) =
      inputMap v N X.mulVecLin (fun i ↦ (G i).mulVecLin) i (c, t + c • l i) := by
  rw [frame_apply, inputMap_apply, T_eq N B hb]
  simp only [forget, w0, Matrix.mulVecLin_apply, Matrix.mulVec_add, Matrix.add_mulVec,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, smul_add]
  apply Prod.ext <;> dsimp only <;> ac_rfl

/-- The frames produced by the forgetful map give exactly the chart inputs. -/
theorem inputs_eq (hb : ∀ i r j, B i r j = N i (Pi.single r 1) j) (i : ι) :
    inputs v N X.mulVecLin (fun i ↦ (G i).mulVecLin) i =
      LinearMap.range (frame (forget (d := fun i ↦ Fintype.card β - a i)
        ((X, l), v, G, B)) i) := by
  apply Submodule.ext
  intro y
  constructor
  · rintro ⟨⟨c, t⟩, rfl⟩
    exact ⟨(c, t - c • l i), by rw [shift v N X l G B hb, sub_add_cancel]⟩
  · rintro ⟨⟨c, t⟩, rfl⟩
    exact ⟨(c, t + c • l i), (shift v N X l G B hb i c t).symm⟩

theorem inputs_eq_rows (i : ι) :
    inputs v N X.mulVecLin (fun i ↦ (G i).mulVecLin) i =
      LinearMap.range (frame (forget (d := fun i ↦ Fintype.card β - a i)
        ((X, l), v, G, rows N)) i) :=
  inputs_eq v N X l G (rows N) (fun _ _ _ ↦ rfl) i

end Schubert.FrameInputs
