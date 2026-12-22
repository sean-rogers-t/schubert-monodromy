module

public import Schubert.RelativeMarked
public import Schubert.SourceFamily

@[expose] public section

/-!
# Irreducibility of the entire marked source

Arbitrary solution planes, marked lines in them and all input tails
are allowed. In particular no component over the complement of the
finite open is discarded. Each field presentation deforms to a *fixed*
tuple over the same rational function field.
-/

noncomputable section
namespace Schubert.Relative
open CategoryTheory AlgebraicGeometry Global Parametric

universe u
variable (k : Type u) [Field k] {α β ι : Type u}
    [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

theorem deform_marked (hk : 0 < Fintype.card α) (z : Marked k α β a) :
    ∃ T : Total (Rational k (Idx α β a)) α β (Model.inputRanks α β a),
      Parametric.Presents (tuple k (Idx α β a)) T ∧
      marked k (a := a) T (IsLocalRing.closedPoint _) ⤳ z := by
  obtain ⟨K,_,_,T,ht⟩ := marked_fields_cover k z
  obtain ⟨v,hv⟩ := exists_presentation hk T
  obtain ⟨R,_,_,_,x,ρ,hρ,hu,⟨φ,inj,eq,_⟩,_⟩ := Elimination.canonical_axes k v
  have h : ρ.toRingHom ∘ x = v := funext hρ
  obtain ⟨D,hd,hf⟩ := present_family.{u} hk ρ.toRingHom hu x T (h.symm ▸ hv)
  refine ⟨mapTotal φ.toRingHom D,?_,?_⟩
  · have eq' : φ.toRingHom ∘ x = tuple k (Idx α β a) := funext eq
    rw [← eq']
    exact hf _ _
  · rw [← ht,← hd,← marked_natural,← marked_natural]
    exact (ThreePoints.generalizes φ inj _).map (marked k (a := a) D).continuous

/-- A common generic point including all specializations in the boundary. -/
theorem common_marked (hk : 0 < Fintype.card α)
    (z : Marked k α β a) :
    ∃ T : Total (Rational k (Idx α β a)) α β (Model.inputRanks α β a),
      Parametric.Presents (tuple k (Idx α β a)) T ∧
      IsGenericPoint (marked k (a := a) T (IsLocalRing.closedPoint _)) Set.univ := by
  obtain ⟨T,hT,_⟩ := deform_marked k hk z
  refine ⟨T,hT,isGenericPoint_iff_specializes.mpr fun w => iff_of_true ?_ trivial⟩
  obtain ⟨W,hW,hw⟩ := deform_marked k hk w
  rwa [presents_unique hT hW]

theorem irreducible_source [CharZero k] (hk : 0 < Fintype.card α)
    (hm : 0 < Fintype.card β) (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β) :
    IrreducibleSpace (Marked k α β a) := by
  obtain ⟨z,_⟩ := generic_hit k hk hm cap total
  obtain ⟨_,_,h⟩ := common_marked k hk z
  exact (irreducibleSpace_def _).mpr h.isIrreducible

end Schubert.Relative
