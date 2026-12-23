module

public import ThreePlane.Tangent
public import Mathlib.RingTheory.Derivation.Basic

/-!
Full independent frames over a field extension. A frame is a basis,
so no choice of matrix inverse is built into the definition. Its
logarithmic velocity is δg · g⁻¹, characterized by the values on columns.
-/

@[expose] public section
noncomputable section

namespace ThreePlane

open Module

abbrev Frame (L b : Type*) [Field L] := Basis b L (b → L)

namespace Frame

variable {K L b ι : Type*} [Field K] [Field L] [Algebra K L]

def connection (b : Type*) (δ : Derivation K L L) : Connection L (b → L) where
  scalar := δ.toLinearMap.toAddMonoidHom
  vec := {
    toFun := fun x i => δ (x i)
    map_zero' := by ext; simp
    map_add' := by intro x y; ext; simp
  }
  product a b := by
    change δ (a * b) = δ a * b + a * δ b
    rw [δ.leibniz]
    simp [mul_comm, add_comm]
  rule a x := by
    ext i
    change δ (a * x i) = δ a * x i + a * δ (x i)
    rw [δ.leibniz]
    simp [mul_comm, add_comm]

variable (K) in
def logVelocity (g : Frame L b) : Derivation K L L →ₗ[L] End L (b → L) :=
  (g.constr L).toLinearMap.comp
    ({ toFun := fun δ j i => δ (g j i)
       map_add' := by intros; rfl
       map_smul' := by intros; rfl } : Derivation K L L →ₗ[L] (b → b → L))

@[simp]
theorem logVelocity_apply (g : Frame L b) (δ : Derivation K L L) (j i : b) :
    logVelocity K g δ (g j) i = δ (g j i) := by
  change g.constr L (fun u v => δ (g u v)) (g j) i = _
  rw [Basis.constr_basis]

def step (g : Frame L b) (s : Set b) : Submodule L (b → L) :=
  Submodule.span L (g '' s)

theorem moves (g : Frame L b) (δ : Derivation K L L) (s : Set b) :
    (connection b δ).Moves (step g s) (logVelocity K g δ) := by
  apply Connection.moves_span
  rintro _ ⟨j, _, rfl⟩
  have h : (connection b δ).vec (g j) = logVelocity K g δ (g j) :=
    funext fun i => (logVelocity_apply _ _ _ i).symm
  rw [h, sub_self]
  exact Submodule.zero_mem _

variable (K) in
def flagVelocity (g : ι → Frame L b) :
    Derivation K L L →ₗ[L] (ι → End L (b → L)) :=
  LinearMap.pi fun i => logVelocity K (g i)

/-- Column entries of all the input frames, excluding the frame for H. -/
def flagEntries (g : ι → Frame L b) (p : ι × b × b) : L := g p.1 p.2.1 p.2.2

def flagEval (g : ι → Frame L b) :
    (ι → End L (b → L)) →ₗ[L] (ι × b × b → L) where
  toFun Y p := Y p.1 (g p.1 p.2.1) p.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Frame
end ThreePlane
