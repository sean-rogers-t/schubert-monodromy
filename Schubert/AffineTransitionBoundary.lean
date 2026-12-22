module

public import Schubert.AffineTransition
public import Schubert.PivotMap
public import Schubert.GrassField

@[expose] public section

/-! # Boundary cases of the affine chart construction

The index is quotient rank. There is a unique point in ranks zero and
the ambient size. In larger ranks the functor is empty on nonzero rings
and a singleton on the zero ring, as required of the empty scheme.
-/

noncomputable section
namespace Schubert.Atlas
open Module Descent CategoryTheory

universe u
variable {α β : Type u} [Fintype α] [Fintype β] {n : ℕ} {R : Type u} [CommRing R]

omit [Fintype α] [Fintype β] in
theorem chartRing_repeated (p : Fin n → α ⊕ β) (h : ¬ Function.Injective p) :
    Subsingleton (chartRing p) := by
  obtain ⟨i,j,e,ne⟩ := Function.not_injective_iff.mp h
  have c := chartVar_pivot p i
  rw [e,chartVar_pivot] at c
  apply subsingleton_of_zero_eq_one
  simpa [ne] using congrFun c i

theorem chartRing_excess (p : Fin n → α ⊕ β)
    (excess : Fintype.card α + Fintype.card β < n) : Subsingleton (chartRing p) := by
  apply chartRing_repeated
  intro h
  have := Fintype.card_le_of_injective p h
  rw [Fintype.card_fin,Fintype.card_sum] at this
  exact excess.not_ge this

theorem plane_excess [Nontrivial R] (excess : Fintype.card α + Fintype.card β < n) :
    IsEmpty (Plane R α β n) := by
  obtain ⟨m,hm⟩ := Ideal.exists_maximal R
  let _ := Ideal.Quotient.field m
  constructor
  intro P
  have d := GrassField.dimension (mapPlane (Ideal.Quotient.mk m) P)
  rw [finrank_prod,finrank_pi,finrank_pi] at d
  omega

omit [Fintype α] [Fintype β] in
theorem plane_trivial_ring [Subsingleton R] (α β : Type u) (n : ℕ) :
    ∃! _ : Plane R α β n, True := by
  let P : Plane R α β n := {
    toSubmodule := ⊥
    finite_quotient := by
      have : Subsingleton (((α → R) × (β → R)) ⧸ (⊥ : Submodule R ((α → R) × (β → R)))) := inferInstance
      exact Module.Finite.of_surjective (0 : R →ₗ[R] _) (fun _ => ⟨0,Subsingleton.elim _ _⟩)
    projective_quotient := by
      apply Module.Projective.of_split (0 : _ →ₗ[R] R) 0
      exact LinearMap.ext fun _ => Subsingleton.elim _ _
    rankAtStalk_eq := by
      intro p
      have := p.nontrivial
      exact False.elim ((zero_ne_one : (0 : R) ≠ 1) (Subsingleton.elim _ _)) }
  exact ⟨P,trivial,fun Q _ => Grassmannian.ext (Subsingleton.elim _ _)⟩

omit [Fintype α] [Fintype β] in
theorem plane_zero (P : Plane R α β 0) : P.toSubmodule = ⊤ := by
  have z : rankAtStalk (R := R) (_ ⧸ P.toSubmodule) = 0 := funext P.rankAtStalk_eq
  have := (rankAtStalk_eq_zero_iff_subsingleton (R := R)).mp z
  exact top_unique fun x _ => (Submodule.Quotient.mk_eq_zero _).mp (Subsingleton.elim _ _)

omit [Fintype α] [Fintype β] in
theorem delta_zero (p q : Fin 0 → α ⊕ β) : chartDelta p q = 1 := Matrix.det_isEmpty

theorem plane_full (eq : Fintype.card α + Fintype.card β = n) (P : Plane R α β n) :
    P.toSubmodule = ⊥ := by
  let e := (Fintype.equivFinOfCardEq (α := α ⊕ β) (Fintype.card_sum.trans eq)).symm
  have h : IsChart e P := by
    rw [chart_iff_span]
    apply top_unique
    rw [← (std R α β).span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,rfl⟩ := e.surjective i
    exact Or.inr ⟨j,rfl⟩
  let F := (Pi.basisFun R (Fin n)).constr R (fun i => std R α β (e i))
  have inv : F.comp (quotientCoords e P h) = LinearMap.id := by
    apply (std R α β).ext
    intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    change F (chartCoords e P h (e j)) = std R α β (e j)
    rw [chartCoords_pivot, ← Pi.basisFun_apply]
    exact Basis.constr_basis _ _ _ _
  rw [← quotientCoords_ker e P h]
  exact LinearMap.ker_eq_bot.mpr (Function.LeftInverse.injective
    (g := F) (fun x => DFunLike.congr_fun inv x))

theorem plane_exists (R : Type u) [CommRing R]
    (ok : n ≤ Fintype.card α + Fintype.card β) : Nonempty (Plane R α β n) := by
  classical
  have card : Fintype.card (Fin n) ≤ Fintype.card (α ⊕ β) := by
    rw [Fintype.card_fin,Fintype.card_sum]
    exact ok
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le card
  let a : α ⊕ β → Fin n → R := fun j i => if j = p i then 1 else 0
  have norm (i : Fin n) : a (p i) = Pi.single i 1 := by
    funext j
    by_cases h : j = i <;> simp [a,h,p.injective.eq_iff,Ne.symm]
  obtain ⟨φ,_⟩ := (chartRing_evaluate p (CommRingCat.of R) a norm).exists
  exact ⟨mapPlane φ.hom (chartPoint p)⟩

theorem boundary_unique (R α β : Type u) [CommRing R] [Fintype α] [Fintype β]
    (bound : n = 0 ∨ Fintype.card α + Fintype.card β = n) : ∃! _ : Plane R α β n, True := by
  obtain ⟨P⟩ := plane_exists (α := α) (β := β) (n := n) R (by omega)
  refine ⟨P,trivial,fun Q _ => Grassmannian.ext ?_⟩
  rcases bound with rfl | eq
  · exact (plane_zero Q).trans (plane_zero P).symm
  · exact (plane_full eq Q).trans (plane_full eq P).symm

end Schubert.Atlas
