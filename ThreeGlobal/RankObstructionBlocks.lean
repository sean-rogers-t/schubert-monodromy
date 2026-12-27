module

public import ThreeGlobal.RankObstructionBase

/-!
# Rectangular blocks in repeated dimension vectors
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

variable {r s t m k : ℕ}

def multiple (m : ℕ) (a : ArmVertex ι n → ℕ) : ArmVertex ι n → ℕ := fun v => m * a v

theorem multiple_eq (m : ℕ) (a : ArmVertex ι n → ℕ) : multiple m a = m • a := by
  funext v
  simp [multiple]

def tag (i : Fin m) (j : Fin s) : Fin (m * s) := finProdFinEquiv (i,j)

def block (i : Fin m) (j : Fin k) (M : Matrix (Fin (m*r)) (Fin (k*s)) L) :
    Matrix (Fin r) (Fin s) L := M.submatrix (tag i) (tag j)

def assemble (X : Fin m → Fin k → Matrix (Fin r) (Fin s) L) :
    Matrix (Fin (m*r)) (Fin (k*s)) L := Matrix.of (fun i j =>
  let p := finProdFinEquiv.symm i
  let q := finProdFinEquiv.symm j
  X p.1 q.1 p.2 q.2)

def stack (X : Fin m → Matrix (Fin r) (Fin s) L) :
    Matrix (Fin (m*r)) (Fin (m*s)) L :=
  assemble fun i j => if i = j then X i else 0

omit [Field L] in
theorem block_assemble (i : Fin m) (j : Fin k) (X : Fin m → Fin k → Matrix (Fin r) (Fin s) L) :
    block i j (assemble X) = X i j := by
  ext p q
  simp only [block,assemble,tag,Matrix.submatrix_apply, Matrix.of_apply, Equiv.symm_apply_apply]

theorem block_stack (i j : Fin m) (X : Fin m → Matrix (Fin r) (Fin s) L) :
    block i j (stack X) = if i = j then X i else 0 :=
  block_assemble _ _ _

omit [Field L] in
theorem block_ext {M N : Matrix (Fin (m*r)) (Fin (k*s)) L}
    (h : ∀ i j, block i j M = block i j N) : M = N := by
  ext x y
  obtain ⟨⟨i,p⟩,rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨j,q⟩,rfl⟩ := finProdFinEquiv.surjective y
  exact congrArg (fun A => A p q) (h i j)

theorem block_mul {l : ℕ} (i : Fin m) (j : Fin k)
    (X : Matrix (Fin (m*r)) (Fin (l*t)) L) (Y : Matrix (Fin (l*t)) (Fin (k*s)) L) :
    block i j (X * Y) = ∑ a : Fin l, block i a X * block a j Y := by
  ext p q
  simp only [block,Matrix.sum_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
  rfl

theorem block_mul_stack (i : Fin m) (j : Fin k)
    (X : Matrix (Fin (m*r)) (Fin (k*t)) L) (Y : Fin k → Matrix (Fin t) (Fin s) L) :
    block i j (X * stack Y) = block i j X * Y j := by
  rw [block_mul,Finset.sum_eq_single j]
  · simp [block_stack]
  · intro a _ ne
    simp [block_stack,ne]
  simp

theorem block_stack_mul (i : Fin m) (j : Fin k)
    (X : Fin m → Matrix (Fin r) (Fin t) L) (Y : Matrix (Fin (m*t)) (Fin (k*s)) L) :
    block i j (stack X * Y) = X i * block i j Y := by
  rw [block_mul,Finset.sum_eq_single i]
  · simp [block_stack]
  · intro a _ ne
    simp [block_stack,Ne.symm ne]
  simp

omit [Field L] in
theorem block_map (i : Fin m) (j : Fin k) (M : Matrix (Fin (m*r)) (Fin (k*s)) L) (f : L → L) :
    block i j (M.map f) = (block i j M).map f := rfl

def many (X : Fin m → Family a L) : Family (multiple m a) L :=
  fun e => stack fun i => X i e

def piece (i : Fin k) (j : Fin m)
    (X : VertexMaps (multiple m a) (multiple k b) L) : VertexMaps a b L :=
  fun v => block i j (X v)

theorem many_intertwines {M : Fin m → Family a L} {N : Fin k → Family b L}
    {X : VertexMaps (multiple m a) (multiple k b) L} (h : Intertwines (many M) (many N) X)
    (i : Fin k) (j : Fin m) : Intertwines (M j) (N i) (piece i j X) := by
  intro e
  change block i j (X (armTarget e)) * M j e = N i e * block i j (X (armSource e))
  exact (block_mul_stack i j _ (fun j => M j e)).symm.trans
    ((congrArg (block i j) (h e)).trans (block_stack_mul i j (fun i => N i e) _))

theorem some_piece {X : VertexMaps (multiple m a) (multiple k b) L}
    (h : X ≠ 0) : ∃ i j, piece i j X ≠ 0 := by
  by_contra! hn
  apply h
  funext v
  exact block_ext (m := k) (k := m) (r := b v) (s := a v)
    (fun i j => congrFun (hn i j) v)

end ThreePlane.Exchange.Obstruction
