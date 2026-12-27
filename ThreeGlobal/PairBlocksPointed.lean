module

public import ThreeGlobal.PairBlocksRank
public import ThreeGlobal.PairLiftsTensor

/-!
# Pointed tests of the graph chart

The pivot determinants are invertible at the reference point, hence
also on all its pointed local tests.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Pair

variable {K L A B T D : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    {w : A →ₐ[K] L} {w' : B →ₐ[K] L}

section Graphs

variable {d : Diagram} {p : Pairs d L}

/-- Lifts in the pivot chart over a pointed test algebra. -/
abbrev GraphLifts (p : Pairs d L) (w : A →ₐ[K] L) :=
  {z : Pairs d A // z.map w.toRingHom = p}

def GraphLifts.map (z : GraphLifts p w) (f : A →ₐ[K] B) (hf : w'.comp f = w) :
    GraphLifts p w' :=
  ⟨z.val.map f.toRingHom, by
    rw [← Pairs.map_comp]
    change z.val.map (w'.comp f).toRingHom = p
    rw [hf, z.property]⟩

variable [Fintype d.V]

def GraphLifts.point (z : GraphLifts p w) : Pointed (chartMap K p).toRingHom w :=
  ⟨chartMap K z.val, by
    change (w.comp (chartMap K z.val)).toRingHom = _
    rw [← chartMap_map, z.property]⟩

theorem GraphLifts.point_bijective (p : Pairs d L) (w : A →ₐ[K] L) [IsLocalHom w] :
    Function.Bijective (GraphLifts.point (p := p) (w := w)) := by
  constructor
  · intro x y h
    exact Subtype.ext (chartMap_injective K (congrArg Subtype.val h))
  · intro z
    have he : w.comp z.val = chartMap K p := AlgHom.toRingHom_injective z.property
    have hp (v) : IsUnit (z.val (pivotDet d K v)) := by
      rw [← isUnit_map_iff w, ← AlgHom.comp_apply, he]
      exact chartMap_pivot K p v
    obtain ⟨q,hq⟩ := chartMap_surjective K z.val hp
    have hr : q.map w.toRingHom = p := by
      apply chartMap_injective K
      rw [chartMap_map, hq, he]
    exact ⟨⟨q, hr⟩, Subtype.ext hq⟩

def pointedGraph (p : Pairs d L) (w : A →ₐ[K] L) [IsLocalHom w] :
    Pointed (chartMap K p).toRingHom w ≃ GraphLifts p w :=
  (Equiv.ofBijective GraphLifts.point (GraphLifts.point_bijective p w)).symm

theorem pointedGraph_natural [IsLocalHom w] [IsLocalHom w']
    (z : Pointed (chartMap K p).toRingHom w) (f : A →ₐ[K] B) (hf : w'.comp f = w) :
    pointedGraph p w' (z.map f hf) = (pointedGraph p w z).map f hf := by
  apply (pointedGraph p w').symm.injective
  rw [Equiv.symm_apply_apply]
  apply Subtype.ext
  change f.comp z.val = chartMap K ((pointedGraph p w z).val.map f.toRingHom)
  have h : chartMap K (pointedGraph p w z).val = z.val :=
    congrArg Subtype.val ((pointedGraph p w).symm_apply_apply z)
  rw [chartMap_map, h]

end Graphs

end ThreePlane.Pair
