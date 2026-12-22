module

public import Schubert.BaseRepresent
public import Schubert.RelativeProblem

@[expose] public section

/-!
# A free polynomial chart is an open immersion in the input scheme

The product locus is the finite intersection of the pivot opens from
each individual Grassmannian. Its lifting property is checked on all
schemes using the explicit chart-entry rings.
-/

noncomputable section
namespace Schubert.BaseVars
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Relative Global

universe u

theorem open_chart {X Y : Scheme.{u}} (U : Y.Opens) (j : X ⟶ Y)
    (le : Set.range j ⊆ U)
    (uniq : ∀ (T : Scheme.{u}) (f : T ⟶ Y), Set.range f ⊆ U → ∃! g : T ⟶ X, g ≫ j = f) :
    IsOpenImmersion j ∧ Set.range j = U := by
  obtain ⟨s,hs,-⟩ := uniq U U.ι (Scheme.Opens.range_ι U).le
  let t := IsOpenImmersion.lift U.ι j (le.trans (Scheme.Opens.range_ι U).ge)
  have ht : t ≫ U.ι = j := IsOpenImmersion.lift_fac _ _ _
  have : IsIso t := by
    refine ⟨s,?_,?_⟩
    · apply (uniq _ j le).unique
      · rw [Category.assoc,hs,ht]
      · rw [Category.id_comp]
    · rw [← cancel_mono U.ι,Category.assoc,ht,hs,Category.id_comp]
  refine ⟨by rw [← ht]; infer_instance,le.antisymm ?_⟩
  intro y hy
  exact ⟨s ⟨y,hy⟩,congrArg (fun u => u ⟨y,hy⟩) hs⟩

variable (k : Type u) [Field k] {α β ι : Type u}
    [Fintype α] [Fintype β] [Fintype ι] (a : ι → ℕ)
    (p : ∀ i, Fin (Model.inputRanks α β a i) → α ⊕ β) (hp : ∀ i, Function.Injective (p i))

abbrev factors (α β : Type u) [Fintype α] [Fintype β] (a : ι → ℕ) (i : ι) :=
  Grass α β (Model.inputRanks α β a i)

abbrev component (i : ι) : Base k α β a ⟶ factors α β a i :=
  down k α β a ≫ Limits.Pi.π (factors α β a) i

abbrev patch (i : ι) : Spec (chartRing (p i)) ⟶ factors α β a i :=
  (grass α β (Model.inputRanks α β a i)).chart (p i)

instance patch_open (i : ι) : IsOpenImmersion (patch a p i) :=
  Atlas.Data.chart_open_immersion _ _

def locus : (Base k α β a).Opens where
  carrier := {b | ∀ i, component k (α:=α) (β:=β) a i b ∈ Set.range (patch a p i)}
  is_open' := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      (patch a p i).isOpenEmbedding.isOpen_range.preimage (component k a i).continuous

def chart : Spec (coeff k p) ⟶ Base k α β a :=
  prod.lift (Spec.map (const k p))
    (Limits.Pi.lift (f:=factors α β a) fun i => Spec.map (part k p hp i) ≫ patch a p i)

theorem chart_field : chart k a p hp ≫ prod.fst = Spec.map (const k p) :=
  prod.lift_fst _ _

theorem chart_component (i : ι) : chart k a p hp ≫ component k a i =
    Spec.map (part k p hp i) ≫ patch a p i := by
  erw [component,← Category.assoc,chart,down,prod.lift_snd,Limits.Pi.lift_comp_π]

theorem chart_open : IsOpenImmersion (chart k a p hp) ∧
    Set.range (chart k a p hp) = locus k a p := by
  apply open_chart
  · rintro _ ⟨x,rfl⟩ i
    exact ⟨_,congrArg (fun f => f x) (chart_component k a p hp i).symm⟩
  · intro T f h
    have le (i) : Set.range (f ≫ component k a i) ⊆ Set.range (patch a p i) := by
      rintro _ ⟨x,rfl⟩
      exact h ⟨x,rfl⟩ i
    let z (i) := IsOpenImmersion.lift (patch a p i) _ (le i)
    have hz (i) : z i ≫ patch a p i = f ≫ component k a i :=
      IsOpenImmersion.lift_fac _ _ _
    obtain ⟨u,⟨hu,hv⟩,uniq⟩ := universal_map k p hp (f ≫ prod.fst) z
    refine ⟨u,?_,?_⟩
    · apply prod.hom_ext
      · rw [Category.assoc,chart_field,hu]
      · apply Limits.Pi.hom_ext
        intro i
        change (u ≫ chart k a p hp) ≫ down k α β a ≫ Limits.Pi.π (factors α β a) i = _
        change (u ≫ chart k a p hp) ≫ component k a i = _
        rw [Category.assoc,chart_component,← Category.assoc,hv,hz]
        rfl
    · intro v he
      apply uniq
      refine ⟨by rw [← chart_field k a p hp,← Category.assoc,he],fun i => ?_⟩
      rw [← cancel_mono (patch a p i),Category.assoc,← chart_component k a p hp,
        ← Category.assoc,he,hz]

end Schubert.BaseVars
