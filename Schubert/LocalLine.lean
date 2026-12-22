module

public import Schubert.GlobalPlane
public import Schubert.MarkedIncidence

@[expose] public section

/-! # Unimodular generators and actual Grassmannian lines

A vector with a functional taking value one spans a direct summand
of rank one over any ring. Over a local algebra every Grassmannian
line has such a generator and every such vector on the line spans it.
-/

noncomputable section
namespace Schubert.Global
open Module Descent

variable {K R α β : Type*} [CommRing R] [Fintype α] [Fintype β]

section Splitting

variable {V : Type*} [AddCommGroup V] [Module R V]
    (x : V) (g : V →ₗ[R] R) (hg : g x = 1)

def lineSplit (hg : g x = 1) :
    V ≃ₗ[R] R × (V ⧸ Submodule.span R {x}) := by
  let P := Submodule.span R {x}
  refine LinearEquiv.ofBijective (g.prod P.mkQ) ⟨?_,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have h : v ∈ P := (Submodule.Quotient.mk_eq_zero P).mp (congrArg Prod.snd hv)
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp h
    have hz : g (t • x) = 0 := congrArg Prod.fst hv
    rw [map_smul,hg,smul_eq_mul,mul_one] at hz
    rw [hz,zero_smul]
  · rintro ⟨a,w⟩
    obtain ⟨v,rfl⟩ := P.mkQ_surjective w
    refine ⟨v + (a-g v) • x, Prod.ext ?_ ?_⟩
    · change g (v + (a-g v) • x) = a
      rw [map_add,map_smul,hg,smul_eq_mul,mul_one,add_comm,sub_add_cancel]
    · change P.mkQ (v + (a-g v) • x) = P.mkQ v
      have hz : P.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero P).mpr
        (Submodule.subset_span (Set.mem_singleton _))
      rw [map_add,map_smul,hz,smul_zero,add_zero]

theorem line_projective [Module.Projective R V] (hg : g x = 1) :
    Module.Projective R (V ⧸ Submodule.span R {x}) := by
  let P := Submodule.span R {x}
  let e := lineSplit x g hg
  apply Projective.of_split (e.symm.toLinearMap.comp (LinearMap.inr R R (V ⧸ P))) P.mkQ
  ext y
  change (e (e.symm (0,_))).2 = _
  rw [e.apply_symm_apply]
  rfl

end Splitting

theorem line_span (x : (α → R) × (β → R)) (g : ((α → R) × (β → R)) →ₗ[R] R)
    (hg : g x = 1) :
    ∃ L : Line R α β, L.toSubmodule = Submodule.span R {x} := by
  let P := Submodule.span R {x}
  have hp : Module.Projective R (((α → R) × (β → R)) ⧸ P) := line_projective x g hg
  refine ⟨⟨P,inferInstance,hp,fun p => ?_⟩,rfl⟩
  have := p.nontrivial
  have eq := congrFun (Module.rankAtStalk_eq_of_equiv (lineSplit x g hg)) p
  rw [Module.rankAtStalk_eq_finrank_of_free,finrank_prod,finrank_pi,finrank_pi,
    Module.rankAtStalk_prod,Pi.add_apply,Module.rankAtStalk_self,Pi.one_apply] at eq
  change Fintype.card α + Fintype.card β =
    1 + rankAtStalk (R := R) (((α → R) × (β → R)) ⧸ P) p at eq
  omega


variable [Field K] [Algebra K R] (ρ : R →ₐ[K] K) (hρ : ∀ r, ρ r ≠ 0 → IsUnit r)
  (pos : 0 < Fintype.card α + Fintype.card β)

include hρ pos

theorem line_generator (L : Line R α β) :
    ∃ x ∈ L.toSubmodule, ∃ g : ((α → R) × (β → R)) →ₗ[R] R, g x = 1 := by
  have h : ∃ x ∈ L.toSubmodule, mapAmbient ρ.toRingHom x ≠ 0 := by
    by_contra! bad
    have sub : (mapPlane ρ.toRingHom L).toSubmodule ≤ ⊥ := by
      change Submodule.span K (mapAmbient (α:=α) (β:=β) ρ.toRingHom '' (L.toSubmodule : Set _)) ≤ ⊥
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,rfl⟩
      exact bad x hx
    have dim := line_dim pos (mapPlane ρ.toRingHom L)
    rw [bot_unique sub,finrank_bot] at dim
    exact Nat.zero_ne_one dim
  obtain ⟨x,hx,ne⟩ := h
  have hn : ∃ f : ((α → R) × (β → R)) →ₗ[R] R, ρ (f x) ≠ 0 := by
    by_contra! bad
    apply ne
    apply Prod.ext
    · exact funext fun i => bad ((LinearMap.proj i).comp (LinearMap.fst R _ _))
    · exact funext fun i => bad ((LinearMap.proj i).comp (LinearMap.snd R _ _))
  obtain ⟨f,hf⟩ := hn
  obtain ⟨t,ht⟩ := isUnit_iff_exists_inv'.mp (hρ _ hf)
  exact ⟨x,hx,t • f,ht⟩

/-- Any unimodular vector in a Grassmannian line spans it. -/
theorem line_eq_span (L : Line R α β) (x : (α → R) × (β → R)) (hx : x ∈ L.toSubmodule)
    (g : ((α → R) × (β → R)) →ₗ[R] R) (hg : g x = 1) :
    L.toSubmodule = Submodule.span R {x} := by
  classical
  let F := mapAmbient (α:=α) (β:=β) ρ.toRingHom
  have mem (v) (hv : v ∈ L.toSubmodule) : F v ∈ (mapPlane ρ.toRingHom L).toSubmodule := by
    change F v ∈ Submodule.span K (F '' (L.toSubmodule : Set _))
    exact Submodule.subset_span ⟨v,hv,rfl⟩
  have ne : F x ≠ 0 := by
    intro h
    have := reduce_functional ρ x h g
    rw [hg,map_one] at this
    exact one_ne_zero this
  have sp := eq_span_singleton_of_mem_of_finrank_eq_one
    (line_dim pos (mapPlane ρ.toRingHom L)) (mem x hx) ne
  let v := (Pi.basisFun R (α ⊕ β)).map (LinearEquiv.sumArrowLequivProdArrow α β R R)
  have bij : Function.Bijective (g.comp L.toSubmodule.subtype) := by
    apply GrassGraph.projection_lift ρ hρ (lineSplit x g hg) (Basis.singleton Unit R) v L
    · rintro ⟨⟩
      refine ⟨x,hx,?_⟩
      rintro ⟨⟩
      rw [Basis.singleton_repr,ite_eq_left rfl]
      exact (congrArg ρ hg).trans (map_one _)
    · intro y hy h
      change g y = 0 at h
      apply reduce_functional ρ y
      have hy' := mem y hy
      rw [sp,Submodule.mem_span_singleton] at hy'
      obtain ⟨c,hc⟩ := hy'
      have lift : F (algebraMap K R c • x - y) = 0 := by
        have eq : F (algebraMap K R c • x - y) = c • F x - F y := by
          apply Prod.ext <;> funext i <;>
            simp [F,mapAmbient,Function.comp_apply,smul_eq_mul]
        rw [eq,hc,sub_self]
      have eq := reduce_functional ρ _ lift g
      rw [map_sub,map_smul,hg,h,sub_zero,smul_eq_mul,mul_one,ρ.commutes] at eq
      change c = 0 at eq
      change F y = 0
      rw [← hc,eq,zero_smul]
  apply le_antisymm
  · intro y hy
    apply Submodule.mem_span_singleton.mpr
    refine ⟨g y,?_⟩
    have eq : (⟨g y • x,L.toSubmodule.smul_mem _ hx⟩ : L.toSubmodule) = ⟨y,hy⟩ := by
      apply bij.injective
      change g (g y • x) = g y
      rw [map_smul,hg,smul_eq_mul,mul_one]
    exact congrArg Subtype.val eq
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)

end Schubert.Global
