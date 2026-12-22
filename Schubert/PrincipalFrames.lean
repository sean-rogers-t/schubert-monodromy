module

public import Schubert.PrimitiveFiber
public import Schubert.Witness
public import Schubert.DenseFrame

@[expose] public section

/-! # Finite framed fibers at generic points and in codimension one

The proof has no hypothesis on a particular lift of the given target.
We use primitive equations for each graph, marked coefficient and
frame entry simultaneously. Reindexing variables and extending the
field preserve the principal-relation hypothesis.
-/

noncomputable section
namespace Schubert.Elimination
open MvPolynomial FrameMap

variable {k K σ τ : Type*} [Field k] [Field K] [Algebra k K]

theorem Principal.reindex {y : τ → K} (h : Principal k y) (e : σ ≃ τ) :
    Principal k (y ∘ e) := by
  obtain ⟨f,hf⟩ := h
  let E := renameEquiv k e
  refine ⟨E.symm f, fun p => ?_⟩
  rw [← aeval_rename, hf]
  change f ∣ E p ↔ E.symm f ∣ p
  constructor
  · intro he
    simpa only [AlgEquiv.symm_apply_apply] using map_dvd E.symm he
  · intro he
    simpa only [AlgEquiv.apply_symm_apply] using map_dvd E he

theorem Principal.extend {y : τ → K} (h : Principal k y) (L : Type*) [Field L]
    [Algebra K L] [Algebra k L] [IsScalarTower k K L] :
    Principal k (fun i => algebraMap K L (y i)) := by
  obtain ⟨f,hf⟩ := h
  let g := IsScalarTower.toAlgHom k K L
  refine ⟨f, fun p => ?_⟩
  change aeval (fun i => g (y i)) p = 0 ↔ f ∣ p
  rw [← comp_aeval,AlgHom.comp_apply,← map_zero g, ← hf]
  exact g.injective.eq_iff

variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

theorem finite_framed [CharZero k]
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β) (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (y : Target K α β (fun i => Fintype.card β - a i))
    (hy : Principal k (tEquiv (a := a) y)) :
    Finite {z : SFrame K α β a // forget z = y} := by
  classical
  let : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  obtain ⟨z,_,_,_,hz⟩ := Witness.exists_transverse k α β a hk hm cap total
  obtain ⟨e⟩ := Augmented.exists_equiv a cap total
  have h := finite_fiber (polynomials k α β a)
    (algebraicIndependent_iff_injective_aeval.mpr (pullback_injective e z hz.1))
    (sizes_eq e).symm.le hy
  let U := {x : SrcIdx α β a → K | ∀ i, aeval x (polynomials k α β a i) =
    tEquiv (a := a) y i}
  let g : {w : SFrame K α β a // forget w = y} → U := fun w =>
    ⟨entries w.val, fun i => by
      have eq := eval_polynomials (k := k) w.val
      rw [values,w.property] at eq
      exact congrFun eq i⟩
  let : Finite U := h
  exact Finite.of_injective g fun _ _ he => Subtype.ext
    (entries_injective (congrArg Subtype.val he))

end Schubert.Elimination
