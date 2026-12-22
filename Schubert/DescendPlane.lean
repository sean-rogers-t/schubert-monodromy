module

public import Schubert.DescendRank

@[expose] public section

/-! # Descending a Grassmannian point to finitely many coefficients

Take the entries of a projector with prescribed image. Over any subring
containing these entries the restricted matrix is again a projector, so
its cokernel is finite projective. Scalar extension returns the given
Grassmannian family.
-/

noncomputable section
namespace Schubert.Global
open Module Descent

variable {R α β : Type*} [CommRing R] [Fintype α] [Fintype β] {n : ℕ}

section Projector
variable {V : Type*} [AddCommGroup V] [Module R V]

private theorem find_projector (P : Grassmannian R V n) :
    ∃ f : V →ₗ[R] V, (∀ x, f (f x) = f x) ∧ LinearMap.range f = P.toSubmodule := by
  obtain ⟨s,hs⟩ := P.toSubmodule.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr P.toSubmodule.mkQ_surjective)
  let f := LinearMap.id - s.comp P.toSubmodule.mkQ
  have mem (x) : f x ∈ P.toSubmodule := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change P.toSubmodule.mkQ (x - s (P.toSubmodule.mkQ x)) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (DFunLike.congr_fun hs _).symm
  have fix (x) (hx : x ∈ P.toSubmodule) : f x = x := by
    have zero : P.toSubmodule.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
    change x - s (P.toSubmodule.mkQ x) = x
    rw [zero,map_zero,sub_zero]
  refine ⟨f,fun x => fix _ (mem x),le_antisymm ?_ ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact mem x
  · exact fun x h => ⟨x,fix x h⟩

private theorem projector_coker [Projective R V] (f : V →ₗ[R] V) (idem : ∀ x, f (f x) = f x) :
    Projective R (V ⧸ LinearMap.range f) := by
  let P := LinearMap.range f
  have hz : P ≤ LinearMap.ker (LinearMap.id - f) := by
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,idem,sub_self]
  apply Projective.of_split (P.liftQ _ hz) P.mkQ
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := P.mkQ_surjective z
  have zero : P.mkQ (f x) = 0 := (Submodule.Quotient.mk_eq_zero P).mpr ⟨x,rfl⟩
  change P.mkQ (x - f x) = P.mkQ x
  rw [map_sub,zero,sub_zero]
end Projector

private def std (R α β : Type*) [CommRing R] [Fintype α] [Fintype β] :
    Basis (α ⊕ β) R ((α → R) × (β → R)) :=
  (Pi.basisFun R (α ⊕ β)).map (LinearEquiv.sumArrowLequivProdArrow α β R R)

private def inc (S : Subring R) :
    ((α → S) × (β → S)) →ₗ[S] ((α → R) × (β → R)) where
  toFun := mapAmbient S.subtype
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype α] [Fintype β] in
private theorem inc_injective (S : Subring R) :
    Function.Injective (inc (α:=α) (β:=β) S) := by
  intro x y h
  exact Prod.ext (funext fun i => Subtype.ext (congrArg (fun t => t.1 i) h))
    (funext fun i => Subtype.ext (congrArg (fun t => t.2 i) h))

private theorem inc_std (S : Subring R) (i : α ⊕ β) :
    inc S (std S α β i) = std R α β i := by
  classical
  have eq : S.subtype ∘ (Pi.basisFun S (α ⊕ β)) i = (Pi.basisFun R (α ⊕ β)) i := by
    funext j
    by_cases h : j = i <;> simp [Pi.basisFun_apply,h]
  exact Prod.ext (funext fun a => congrFun eq (.inl a)) (funext fun b => congrFun eq (.inr b))

private theorem inc_span (S : Subring R) :
    Submodule.span R (Set.range (inc (α:=α) (β:=β) S)) = ⊤ := by
  apply top_unique
  rw [← (std R α β).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨_,inc_std S i⟩

/-- Restrict an idempotent whenever all of its coefficients lie in the
subring. The resulting projection commutes with the actual inclusion. -/
private theorem descend_projector
    (f : ((α → R) × (β → R)) →ₗ[R] ((α → R) × (β → R))) (idem : ∀ x, f (f x) = f x) :
    ∃ t : Set R, t.Finite ∧ ∀ S : Subring R, t ⊆ S →
      ∃ g : ((α → S) × (β → S)) →ₗ[S] ((α → S) × (β → S)),
        (∀ x, g (g x) = g x) ∧ Extends S.subtype (LinearMap.range g) (LinearMap.range f) := by
  let u := fun i => f (std R α β i)
  let t := Set.range (fun p : (α ⊕ β) × α => (u p.1).1 p.2) ∪
    Set.range (fun p : (α ⊕ β) × β => (u p.1).2 p.2)
  refine ⟨t,(Set.finite_range _).union (Set.finite_range _),?_⟩
  intro S h
  let v : α ⊕ β → (α → S) × (β → S) := fun i =>
    (fun j => ⟨(u i).1 j,h (Or.inl ⟨(i,j),rfl⟩)⟩,fun j => ⟨(u i).2 j,h (Or.inr ⟨(i,j),rfl⟩)⟩)
  let g := (std S α β).constr S v
  have comm : (inc S).comp g = (f.restrictScalars S).comp (inc S) := by
    apply (std S α β).ext
    intro i
    rw [LinearMap.comp_apply,LinearMap.comp_apply,inc_std]
    change inc S ((std S α β).constr S v (std S α β i)) = _
    rw [Basis.constr_basis]
    rfl
  have eq (x) : inc S (g x) = f (inc S x) := DFunLike.congr_fun comm x
  refine ⟨g,fun x => ?_,extends_range S.subtype g f (inc S) (inc_span S) eq⟩
  apply inc_injective S
  rw [eq,eq,idem]

/-- Every Grassmannian family descends to every subring containing a
specified finite set of coefficients. -/
theorem plane_descend (P : Plane R α β n) :
    ∃ t : Set R, t.Finite ∧ ∀ S : Subring R, t ⊆ S →
      ∃ P₀ : Plane S α β n, mapPlane S.subtype P₀ = P := by
  obtain ⟨f,hf,pf⟩ := find_projector P
  obtain ⟨t,ht,restrict⟩ := descend_projector f hf
  refine ⟨t,ht,fun S h => ?_⟩
  obtain ⟨g,hg,ext⟩ := restrict S h
  rw [pf] at ext
  have hp := projector_coker g hg
  let P₀ : Plane S α β n := ⟨LinearMap.range g,inferInstance,hp,
    descend_rank S (LinearMap.range g) P ext⟩
  exact ⟨P₀,Grassmannian.ext ext⟩

end Schubert.Global
