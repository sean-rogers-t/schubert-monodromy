module

public import Schubert.SheetsDegree
public import Mathlib.FieldTheory.Normal.Basic

@[expose] public section

/-!
# Galois action and transitivity on the actual solution subspaces

Postcomposition of embeddings induces a permutation representation. We
verify on each graph that it agrees with change of scalars on the actual
Grassmannian. Normality gives transitivity of this representation.
-/

noncomputable section
namespace Schubert.Sheets
open FrameMap Intrinsic FrameInputs Relative MvPolynomial

variable {k F S E : Type*} [Field k] [Field F] [Field S] [Field E]
  [Algebra k F] [Algebra k S] [Algebra k E]


open Module Global GrassIncidence Descent

section Conjugacy
variable [Algebra F S] [Algebra F E]

/-- Any two embeddings in a normal extension are conjugate. -/
theorem embeddings_conjugate [Normal F E] (f g : S →ₐ[F] E) :
    ∃ σ : E ≃ₐ[F] E, σ.toAlgHom.comp f = g := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower F S E := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  let σ := AlgEquiv.ofBijective (g.liftNormal E) (AlgHom.normal_bijective F E E _)
  exact ⟨σ,AlgHom.ext fun x => g.liftNormal_commutes E x⟩

/-- The permutation representation given by postcomposition. -/
def onEmbeddings (F S E : Type*) [Field F] [Field E] [Field S] [Algebra F E] [Algebra F S] :
    (E ≃ₐ[F] E) →* Equiv.Perm (S →ₐ[F] E) where
  toFun σ :=
    { toFun := fun f => σ.toAlgHom.comp f
      invFun := fun f => σ.symm.toAlgHom.comp f
      left_inv := fun f => AlgHom.ext fun t => σ.symm_apply_apply (f t)
      right_inv := fun f => AlgHom.ext fun t => σ.apply_symm_apply (f t) }
  map_one' := Equiv.Perm.ext fun _ => AlgHom.ext fun _ => rfl
  map_mul' _ _ := Equiv.Perm.ext fun _ => AlgHom.ext fun _ => rfl

end Conjugacy


variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
  [Algebra F S] [IsScalarTower k F S]
  {y : Target F α β (fun i => Fintype.card β - a i)} {z : SFrame S α β a}

variable [Algebra F E] [IsScalarTower k F E]

/-- A geometric solution, as a Grassmannian point of the prescribed codimension. -/
def solutionPlane (P : Fiber (a:=a) E y) : SolutionsGr E α β :=
  GrassField.ofSubmodule P.val _ (by
    rw [P.property.1,finrank_prod,finrank_pi,finrank_pi])

namespace Cover

def action (C : Cover k y z) :
    (E ≃ₐ[F] E) →* Equiv.Perm (Fiber (a:=a) E y) where
  toFun σ := (C.sheets (E:=E)).symm.trans ((onEmbeddings F S E σ).trans C.sheets)
  map_one' := by
    apply Equiv.Perm.ext
    intro P
    change C.sheets (onEmbeddings F S E 1 (C.sheets.symm P)) = P
    rw [map_one,Equiv.Perm.one_apply,Equiv.apply_symm_apply]
  map_mul' := by
    intro σ τ
    apply Equiv.Perm.ext
    intro P
    change C.sheets (onEmbeddings F S E (σ * τ) (C.sheets.symm P)) =
      C.sheets (onEmbeddings F S E σ (C.sheets.symm (C.sheets
        (onEmbeddings F S E τ (C.sheets.symm P)))))
    rw [map_mul,Equiv.Perm.mul_apply,Equiv.symm_apply_apply]

theorem action_sheet (C : Cover k y z) (σ : E ≃ₐ[F] E) (f : S →ₐ[F] E) :
    C.action σ (C.sheets f) = C.sheets (σ.toAlgHom.comp f) := by
  change C.sheets (onEmbeddings F S E σ (C.sheets.symm (C.sheets f))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem transitive (C : Cover k y z) [Normal F E] (P Q : Fiber (a:=a) E y) :
    ∃ σ : E ≃ₐ[F] E, C.action σ P = Q := by
  obtain ⟨f,rfl⟩ := C.sheets.surjective P
  obtain ⟨g,rfl⟩ := C.sheets.surjective Q
  obtain ⟨σ,hσ⟩ := embeddings_conjugate f g
  exact ⟨σ,(C.action_sheet σ f).trans (congrArg C.sheets hσ)⟩

/-- The embedding action is the actual action by change of scalars on
the Grassmannian, with the same variance as the action on coefficients. -/
theorem geometric_action (C : Cover k y z) (σ : E ≃ₐ[F] E) (P : Fiber (a:=a) E y) :
    solutionPlane (C.action σ P) = mapPlane σ.toAlgHom.toRingHom (solutionPlane P) := by
  have chart (f : S →ₐ[F] E) :
      solutionPlane (C.sheets f) = H (sourceMap f.toRingHom z).1.1 := by
    apply Grassmannian.ext
    change graph (sourceMap f.toRingHom z) = _
    ext x
    rw [mem_H,mem_graph]
    exact sub_eq_zero
  obtain ⟨f,rfl⟩ := C.sheets.surjective P
  rw [C.action_sheet,chart,chart]
  apply Grassmannian.ext
  exact (Descent.extends_H σ.toAlgHom.toRingHom (sourceMap f.toRingHom z).1.1).symm

theorem geometric_transitive (C : Cover k y z) [Normal F E] (P Q : Fiber (a:=a) E y) :
    ∃ σ : E ≃ₐ[F] E, mapPlane σ.toAlgHom.toRingHom (solutionPlane P) = solutionPlane Q := by
  obtain ⟨σ,hσ⟩ := C.transitive P Q
  exact ⟨σ,(C.geometric_action σ P).symm.trans (congrArg solutionPlane hσ)⟩

end Cover
end Schubert.Sheets
