module

public import Schubert.MatrixModel
public import Schubert.FrameReduction

@[expose] public section

/-!
# Differential of the explicit forgetful map

After invertible linear changes of source and target coordinates over
the coefficient ring, the linear term is exactly multiplication by the
augmented matrix on the first summand and identity on all other coordinates.
The statement also applies over polynomial rings before specialization.
-/

noncomputable section
namespace Schubert.FrameMap
open Matrix Augmented Framed

variable {R α β ι : Type*} [CommRing R] [Fintype α] [Fintype β] [Fintype ι]
  [DecidableEq β] [DecidableEq ι] {a : ι → ℕ}

abbrev Passive (R α β : Type*) [Fintype β] {ι : Type*} (a : ι → ℕ) :=
  (ι → α → R) × (∀ i, Matrix α (Fin (Fintype.card β - a i)) R) ×
    (∀ i, Matrix β (Fin (Fintype.card β - a i)) R)

abbrev Common (R α β : Type*) [Fintype β] {ι : Type*} (a : ι → ℕ) :=
  (ι × β → R) × Passive R α β a

def flatten : (ι → β → R) ≃ₗ[R] (ι × β → R) where
  toFun y := fun j => y j.1 j.2
  invFun w := fun i r => w (i,r)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sourceChange (e : (ι × β) ≃ Out α β ι a)
    (z : Source R α β (fun i => Fintype.card β - a i)) :
    Source R α β (fun i => Fintype.card β - a i) ≃ₗ[R] Common R α β a :=
  (S z).trans ((pack e).prodCongr (LinearEquiv.refl R _))

def targetChange (z : Source R α β (fun i => Fintype.card β - a i)) :
    Target R α β (fun i => Fintype.card β - a i) ≃ₗ[R] Common R α β a :=
  (T z).trans (flatten.prodCongr (LinearEquiv.refl R _))

/-- The displayed polynomial determinant is the nonidentity determinant
in these moving frames. No denominators are used. -/
theorem differential_block (e : (ι × β) ≃ Out α β ι a)
    (z : Source R α β (fun i => Fintype.card β - a i)) (u : Common R α β a) :
    targetChange z (lin z ((sourceChange e z).symm u)) =
      (raw e z.2.1 z.2.2.2 *ᵥ u.1, u.2) := by
  change (flatten.prodCongr (LinearEquiv.refl R (Passive R α β a)))
    (T z (lin z ((S z).symm ((pack e).symm u.1, u.2)))) = _
  rw [block_form]
  refine Prod.ext ?_ rfl
  funext ⟨i,r⟩
  have he := raw_apply e z.2.1 z.2.2.2 ((pack e).symm u.1) i r
  rw [LinearEquiv.apply_symm_apply] at he
  exact he.symm

/-- In the field chart, the same block is precisely the matrix whose
left kernel describes the tensor relation. -/
theorem differential_field {K : Type*} [Field K] (e : (ι × β) ≃ Out α β ι a)
    (z : Source K α β (fun i => Fintype.card β - a i)) (N : Equations K ι β a)
    (hb : ∀ i r j, z.2.2.2 i r j = N i (Pi.single r 1) j) (u : Common K α β a) :
    targetChange z (lin z ((sourceChange e z).symm u)) =
      (matrix e z.2.1 N *ᵥ u.1, u.2) := by
  have hB : z.2.2.2 = fun i => Matrix.of fun r j => N i (Pi.single r 1) j := by
    funext i
    ext r j
    exact hb i r j
  rw [differential_block, hB, raw_field]

end Schubert.FrameMap
