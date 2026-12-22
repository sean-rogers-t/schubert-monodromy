module

public import Schubert.SpreadDoubleAffine

@[expose] public section

/-! # Generation of geometric local fiber algebras by one square-zero element -/

noncomputable section
namespace Schubert.SpreadDouble
open IsLocalRing AlgebraicGeometry CategoryTheory Stalk FiberStalk Parameter

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X Y X' Y' : Scheme.{u}} {U : X.Opens} {V : Y.Opens}
    {f : X ⟶ Y} {base : Y ⟶ Spec ↧k} {f' : X' ⟶ Y'} {base' : Y' ⟶ Spec ↧K}
    {r : X' ⟶ X} {s : Y' ⟶ Y}

theorem square_in_fiber (comm : r ≫ f = f' ≫ s) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (le : U ≤ f ⁻¹ᵁ V) (x : Spec ↧K ⟶ X')
    (h : r (atPoint x) ∈ U) (h' : s (atPoint (x ≫ f')) ∈ V)
    {a c d : Γ(X,U)} {b : Γ(Y,V)}
    (hb : germ h' b ∈ maximalIdeal (Y.presheaf.stalk (s (atPoint (x ≫ f')))))
    (hd : IsUnit (germ h d)) (eq : c * (f.appLE V U le).hom b = a^2 * d) :
    geo x r h a ^ 2 ∈ kerFiber x f' := by
  have u : IsUnit (geo x r h d) := hd.map (r.stalkMap (atPoint x)).hom
  apply (Ideal.mul_unit_mem_iff_mem _ u).mp
  rw [← map_pow,← map_mul,← eq,map_mul]
  apply Ideal.mul_mem_left
  have tr := RingHom.congr_fun (geo_comm comm hU hV le x h h') b
  rw [← RingHom.comp_apply (geo x r h) (f.appLE V U le).hom,tr]
  apply Ideal.mem_map_of_mem (localMap x f')
  intro hunit
  exact hb (isUnit_of_map_unit (s.stalkMap (atPoint (x ≫ f'))).hom _ hunit)

theorem spread (f : X ⟶ Y) [LocallyOfFiniteType f] (base : Y ⟶ Spec ↧k)
    (η : X) [IsDomain (X.presheaf.stalk η)] [IsDiscreteValuationRing (X.presheaf.stalk η)]
    (sq : SquareAt f η) (sur : Function.Surjective (f.residueFieldMap η).hom) :
    ∃ W : X.Opens, η ∈ W ∧
      ∀ {K : Type u} [Field K] [Algebra k K] {X' Y' : Scheme.{u}}
        (f' : X' ⟶ Y') (base' : Y' ⟶ Spec ↧K) (r : X' ⟶ X) (s : Y' ⟶ Y),
      IsPullback r (f' ≫ base') (f ≫ base) (Spec.map (CommRingCat.ofHom (algebraMap k K))) →
      r ≫ f = f' ≫ s → ∀ x : Spec ↧K ⟶ X', (x ≫ f') ≫ base' = 𝟙 _ →
      atPoint (x ≫ r) ∈ W → η ⤳ atPoint (x ≫ r) →
      ∃ t : ring x, t ∈ maximalIdeal (ring x) ∧ t^2 ∈ kerFiber x f' ∧
        maximalIdeal (ring x) ≤ kerFiber x f' ⊔ Ideal.span {t} := by
  obtain ⟨V,hV,v,-⟩ := exists_isAffineOpen_mem_and_subset (show f η ∈ (⊤ : Y.Opens) from trivial)
  obtain ⟨U,hU,u,le⟩ := exists_isAffineOpen_mem_and_subset (show η ∈ f ⁻¹ᵁ V from v)
  obtain ⟨a,b,c,d,ha,ha₂,hb,-,-,hd,eq⟩ := sections f hU hV le u sq
  have ft : (f.appLE V U le).hom.FiniteType :=
    HasRingHomProperty.appLE @LocallyOfFiniteType f inferInstance ⟨V,hV⟩ ⟨U,hU⟩ le
  obtain ⟨t,ht⟩ := finite_generators (f.appLE V U le).hom ft
  obtain ⟨W,hW,good⟩ := finitely_many f hU hV le u sur a (generates _ ha ha₂) t
  refine ⟨W ⊓ X.basicOpen d,⟨hW,(X.mem_basicOpen _ _ u).mpr hd⟩,?_⟩
  intro L _ _ X' Y' f' base' r s pbX comm x hx mem sp
  have h : r (atPoint x) ∈ U := X.basicOpen_le d mem.2
  have yy : s (atPoint (x ≫ f')) = f (r (atPoint x)) :=
    congrArg (fun g => g (atPoint x)) comm.symm
  have h' : s (atPoint (x ≫ f')) ∈ V := yy.symm ▸ (show f (r (atPoint x)) ∈ V from le h)
  have sp' : f η ⤳ s (atPoint (x ≫ f')) := by
    rw [yy]
    exact sp.map f.continuous
  have ta : geo x r h a ∈ maximalIdeal (ring x) :=
    fun hu => specializes_nonunit sp u h ha (isUnit_of_map_unit (r.stalkMap (atPoint x)).hom _ hu)
  refine ⟨_,ta,square_in_fiber comm hU hV le x h h' (specializes_nonunit sp' v h' hb)
    ((X.mem_basicOpen _ _ h).mp mem.2) eq,maximal_le x f' base' hx _ ta ?_⟩
  intro R _ p q pq hp hq
  have same := on_base comm x h h' p q pq hU hV le
  apply geometric_ext pbX x h p q pq hU
  apply ht _ _ _ same
  intro z hz
  obtain ⟨b',s',c',d',hc,hs,he⟩ := good _ mem.1 h z hz
  exact separate_section (f.appLE V U le).hom (geo x r h) p q hp hq
    (fun b => RingHom.congr_fun same b) (hc.map (r.stalkMap (atPoint x)).hom)
    (hs.map (r.stalkMap (atPoint x)).hom) he

end Schubert.SpreadDouble
