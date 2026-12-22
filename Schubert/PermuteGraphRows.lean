module

public import Mathlib.LinearAlgebra.Prod

@[expose] public section

/-! # Row permutations of a split ambient space

A permutation lists the old rows in new order. No assumptions on the
matrix rank or either index set are needed.
-/

namespace Schubert.Reindex

variable {α β : Type*}

/-- Read one coordinate of a pair of vectors. -/
def coord {K : Type*} (x : (α → K) × (β → K)) (i : α ⊕ β) : K := Sum.elim x.1 x.2 i

variable (K : Type*)

def rowFun (p : Equiv.Perm (α ⊕ β)) (x : (α → K) × (β → K)) :
    (α → K) × (β → K) :=
  (fun a => coord x (p (.inl a)), fun b => coord x (p (.inr b)))

theorem coord_rowFun (p : Equiv.Perm (α ⊕ β)) (x : (α → K) × (β → K))
    (i : α ⊕ β) : coord (rowFun K p x) i = coord x (p i) := by
  cases i <;> rfl

variable [CommRing K]

theorem coord_add (x y : (α → K) × (β → K)) (i : α ⊕ β) :
    coord (x + y) i = coord x i + coord y i := by cases i <;> rfl

theorem coord_smul (c : K) (x : (α → K) × (β → K)) (i : α ⊕ β) :
    coord (c • x) i = c * coord x i := by cases i <;> rfl

/-- The new coordinate at `i` is the original coordinate at `p i`. -/
def rows (p : Equiv.Perm (α ⊕ β)) :
    ((α → K) × (β → K)) ≃ₗ[K] ((α → K) × (β → K)) where
  toFun := rowFun K p
  invFun := rowFun K p.symm
  left_inv x := by
    apply Prod.ext <;> funext i
    · exact (coord_rowFun K p x (p.symm (.inl i))).trans (by rw [p.apply_symm_apply]; rfl)
    · exact (coord_rowFun K p x (p.symm (.inr i))).trans (by rw [p.apply_symm_apply]; rfl)
  right_inv x := by
    apply Prod.ext <;> funext i
    · exact (coord_rowFun K p.symm x (p (.inl i))).trans (by rw [p.symm_apply_apply]; rfl)
    · exact (coord_rowFun K p.symm x (p (.inr i))).trans (by rw [p.symm_apply_apply]; rfl)
  map_add' x y := Prod.ext (funext fun i => coord_add K x y (p (.inl i)))
    (funext fun i => coord_add K x y (p (.inr i)))
  map_smul' c x := Prod.ext (funext fun i => coord_smul K c x (p (.inl i)))
    (funext fun i => coord_smul K c x (p (.inr i)))

variable (p : Equiv.Perm (α ⊕ β)) (x : (α → K) × (β → K))
theorem rows_inl (a : α) : (rows K p x).1 a = coord x (p (.inl a)) := rfl
theorem rows_inr (b : β) : (rows K p x).2 b = coord x (p (.inr b)) := rfl

theorem coord_rows (i : α ⊕ β) : coord (rows K p x) i = coord x (p i) :=
  coord_rowFun K p x i

theorem rows_symm : (rows K p).symm = rows K p.symm := rfl

end Schubert.Reindex
