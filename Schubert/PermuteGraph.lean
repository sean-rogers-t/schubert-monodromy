module

public import Schubert.PermuteGraphRows
public import Schubert.ChartInputs
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-! # Covering every solution plane by reordered graph charts

Restrict all coordinate functionals to a subspace. Choose an independent
subfamily spanning these restrictions. Since the restrictions jointly
separate points, this gives exactly as many coordinates as the subspace
dimension. A permutation can put these first.
-/

noncomputable section
namespace Schubert.Reindex
open Module

variable {K α β : Type*} [Field K]

/-- From a separating family of linear functionals, choose a coordinate
system of size exactly the dimension. -/
theorem separating_subfamily {V I : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype I] [Fintype α]
    (f : I → V →ₗ[K] K) (sep : ∀ x : V, (∀ i, f i x = 0) → x = 0)
    (hdim : finrank K V = Fintype.card α) :
    ∃ u : α ↪ I, ∀ x : V, (∀ i, f (u i) x = 0) → x = 0 := by
  classical
  obtain ⟨κ,a,ha,eq,li⟩ := exists_linearIndependent' K f
  let _ := Fintype.ofInjective a ha
  have ker (x : V) (hx : ∀ i, f (a i) x = 0) : x = 0 := by
    apply sep
    intro i
    have mem : f i ∈ Submodule.span K (Set.range (f ∘ a)) := by
      rw [eq]
      exact Submodule.subset_span ⟨i,rfl⟩
    refine Submodule.span_induction (p := fun g _ => g x = 0) ?_ rfl ?_ ?_ mem
    · rintro _ ⟨j,rfl⟩
      exact hx j
    · intro g h _ _ hg hh
      simp [hg,hh]
    · intro c g _ hg
      simp [hg]
  have card : Fintype.card α = Fintype.card κ := by
    rw [← hdim]
    apply le_antisymm
    · let L : V →ₗ[K] (κ → K) := LinearMap.pi (f ∘ a)
      have hi : Function.Injective L :=
        LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr
          (fun x h => ker x (fun i => congrFun h i)))
      simpa using LinearMap.finrank_le_finrank_of_injective hi
    · have h := li.fintype_card_le_finrank
      rwa [finrank_linearMap K K, finrank_self, mul_one] at h
  let e := Fintype.equivOfCardEq card
  refine ⟨⟨a ∘ e, ha.comp e.injective⟩,?_⟩
  intro x hx
  apply ker
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  exact hx j

variable [Fintype α] [Fintype β] (H : Submodule K ((α → K) × (β → K)))

def leading (p : Equiv.Perm (α ⊕ β)) : H →ₗ[K] (α → K) :=
  (LinearMap.fst K _ _).comp ((rows K p).toLinearMap.comp H.subtype)

/-- A row permutation making the first projection an isomorphism on H. -/
theorem exists_pivot (hdim : finrank K H = Fintype.card α) :
    ∃ p : Equiv.Perm (α ⊕ β), Function.Bijective (leading H p) := by
  let f : (α ⊕ β) → H →ₗ[K] K := fun i => {
    toFun := fun x => coord x.val i
    map_add' := fun x y => coord_add K x.val y.val i
    map_smul' := fun c x => coord_smul K c x.val i }
  have sep : ∀ x : H, (∀ i, f i x = 0) → x = 0 := fun x hx =>
    Subtype.ext (Prod.ext (funext fun a => hx (.inl a)) (funext fun b => hx (.inr b)))
  obtain ⟨u,hu⟩ := separating_subfamily f sep hdim
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair Sum.inl u Sum.inl_injective u.injective
  have hi : Function.Injective (leading H p) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply hu
    intro a
    rw [← hp a]
    exact congrFun hx a
  refine ⟨p,hi,?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hdim.trans (finrank_pi K).symm)).mp hi

omit [Fintype β] in
theorem graph_of_pivot (p : Equiv.Perm (α ⊕ β)) (hp : Function.Bijective (leading H p)) :
    ∃ X : Matrix β α K, H.map (rows K p).toLinearMap =
      LinearMap.range (ChartInputs.inc X.mulVecLin) := by
  classical
  let e := LinearEquiv.ofBijective (leading H p) hp
  let V := (rows K p).toLinearMap.comp H.subtype
  let W := ((LinearMap.snd K _ _).comp V).comp e.symm.toLinearMap
  refine ⟨W.toMatrix',?_⟩
  rw [LinearMap.mulVecLin_toMatrix']
  apply Submodule.ext
  intro y
  constructor
  · rintro ⟨x,hx,rfl⟩
    let z : H := ⟨x,hx⟩
    refine ⟨e z,Prod.ext rfl ?_⟩
    change (V (e.symm (e z))).2 = (V z).2
    rw [e.symm_apply_apply]
  · rintro ⟨x,rfl⟩
    exact ⟨(e.symm x).val, (e.symm x).property, Prod.ext (e.apply_symm_apply x) rfl⟩

/-- All $k$-planes belong to one of finitely many permuted graph charts. -/
theorem exists_graph (hdim : finrank K H = Fintype.card α) :
    ∃ (p : Equiv.Perm (α ⊕ β)) (X : Matrix β α K),
      H.map (rows K p).toLinearMap = LinearMap.range (ChartInputs.inc X.mulVecLin) := by
  obtain ⟨p,hp⟩ := exists_pivot H hdim
  exact ⟨p,graph_of_pivot H p hp⟩

end Schubert.Reindex
