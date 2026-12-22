module

public import Schubert.PairGeneric

@[expose] public section

/-!
# Conjugating pairs over their common input field

Over an algebraic closure of a generic frame field, the ordered-pair
coordinates form a transcendence basis. Matching any two such bases
yields an embedding. It fixes all input entries, hence the input field,
so normality turns it into an element of the required Galois group.
-/

noncomputable section
namespace Schubert.Pair
open FrameMap Matrix Sheets

universe u

variable {k F K α β ι : Type u} [Field k] [Field F] [Field K]
  [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K]
  [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
  {y : Target F α β (fun i => Fintype.card β - a i)}

omit [Fintype ι] in
theorem values_lift (z : Lifts (a:=a) K y) :
    values z.val = (algebraMap F K) ∘ tEquiv (a:=a) y := by
  rw [values,z.property]
  exact Descent.tEquiv_targetMap _ _

theorem conjugate [CharZero k] [Normal F K] [IsAlgClosed K]
    (size : Sizes α β a) (ind : AlgebraicIndependent k (tEquiv (a:=a) y))
    (full : IntermediateField.adjoin k (Set.range (tEquiv (a:=a) y)) = ⊤)
    (z w z' w' : Lifts (a:=a) K y)
    (ne : w.val.1.1 ≠ z.val.1.1) (ne' : w'.val.1.1 ≠ z'.val.1.1) :
    ∃ σ : K ≃ₐ[F] K, z.val.1.1.map σ = z'.val.1.1 ∧ w.val.1.1.map σ = w'.val.1.1 := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have basis (q : Lifts (a:=a) K y) : IsTranscendenceBasis k (values q.val) := by
    rw [values_lift]
    exact (generating_basis ind full).algebraMap_comp
  obtain ⟨J,S,p,c,d,hc,hd⟩ := common_chart size (basis z) (basis z')
    (z.property.trans w.property.symm) (z'.property.trans w'.property.symm) ne ne'
  obtain ⟨f,hf⟩ := match_basis hc hd.1
  have h : Agree c d f.toRingHom (RingHom.id K) := hf
  have fixed : f.comp (IsScalarTower.toAlgHom k F K) = IsScalarTower.toAlgHom k F K := by
    apply ext_on_generators _ full
    intro j
    have eq := h.target j
    rw [values_lift z,values_lift z'] at eq
    exact eq
  let g : K →ₐ[F] K :=
    { toRingHom := f.toRingHom, commutes' := fun x => DFunLike.congr_fun fixed x }
  exact ⟨AlgEquiv.ofBijective g (AlgHom.normal_bijective F K K g),h.graphs⟩

end Schubert.Pair
