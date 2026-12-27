module

public import ThreeGlobal.ProfileConjugate
public import ThreeGlobal.PairLiftsExact

/-!
# Exactness at the generic flag tuple

Complete the strict entries to independent frame coordinates, apply the
generic transversality theorem and descend the ranks of the row tests.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile
open AlgebraicGeometry CategoryTheory MvPolynomial Schubert.Descent Module
open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Trait ThreePlane.Pair ThreePlane.Cover
open ThreePlane.Place

variable {K L ι S : Type} [Field K] [Field L] [Algebra K L] [CommRing S]
  [CharZero K] [Fintype ι] {k n m : ℕ} {a : ι → Fin k → ℕ}
  {x : ↥(strictIndices ι n) → L}

theorem independent_exact (s : Shape a n m)
    (hi : AlgebraicIndependent K x)
    (Q : Plane L (Fin n) (Fin 0) m)
    (h : RowCuts (baseRows (universalRows K n a m) (aeval (R := K) x).toRingHom)
      (Grass.raw Q)) :
    ExactPlane a m (cellOver L x) (Grass.raw Q) := by
  let Ω := GaugeField L ι n
  let t := extendCell x
  have ht : AlgebraicIndependent K t := extendCell_independent hi
  have hd : ∀ i j, t (i,j,j) ≠ 0 := fun _ _ => ht.ne_zero _
  have he : flagEntries (mixed t hd) = mixEntries t := by
    funext ⟨i,j,r⟩
    exact mixed_apply t hd i j r
  have hmix : AlgebraicIndependent K (flagEntries (mixed t hd)) := by
    rw [he]
    apply entries_independent_of_full_trdeg
    rw [unmix_field K hd]
    exact entries_trdeg_lower_bound (x := t) id ht
  have hs := cell_mixed_steps hd a m
  let g := cellFrame (extendCell x)
  let R := baseRows (universalRows K n a m) (aeval (R := K) x).toRingHom
  have hg : RowSpans g a m (baseRows R (algebraMap L Ω)) := rowSpans_extendCell x a m
  have hΩ := (rowCuts_field_iff hg (raw_local_rank s.size _)).mp
    (raw_rowCuts_map h (algebraMap L Ω))
  have ex : ∀ i j, finrank Ω ↥(Grass.raw (mapPlane (algebraMap L Ω) Q) ⊓ steps g a m i j) =
      j.val + 1 := by
    have sol := (solution_change hs).mp hΩ
    have er := ((sol.transverse_iff_exact_noncritical s).mp (independent_transverse hmix a m _)).1
    intro i j
    rw [show steps g a m = _ from hs]
    exact er i j
  obtain ⟨X,hx⟩ := raw_matrix s.size Q
  have hxe := raw_matrix_map hx (algebraMap L Ω)
  have hL : RowSpans (cellFrame (cellOver L x)) a m R := rowSpans_aeval x a m
  refine ⟨raw_local_rank s.size _, fun i j => ?_⟩
  let M := Matrix.of (R (i,j)) * X
  have hr := rowSpans_rank (P := R) (ρ := algebraMap L Ω) hg hxe hΩ.1
    ex (i,j)
  have hd : (M.map (algebraMap L Ω)).rank ≤ M.rank :=
    rank_le_of_local (ρ := algebraMap L Ω) (RingHom.id L) M
  have hv := rank_of_row_span (hL (i,j)) hx
  rw [Solution.subspaces, raw_local_rank s.size] at hv
  have hl := ((rowCuts_field_iff hL (raw_local_rank s.size Q)).mp h).2 i j
  change (M.map (algebraMap L Ω)).rank = k - (j.val + 1) at hr
  change M.rank + finrank L ↥(Grass.raw Q ⊓ steps (cellFrame (cellOver L x)) a m i j) = k at hv
  omega

/-- The concrete generic flag entries read in the closure itself. -/
theorem generic_entries (K ι : Type) [Field K] (n : ℕ) :
    ∃ y : ↥(strictIndices ι n) → Generic K ι n, AlgebraicIndependent K y ∧
      geometricCell K ι n = cellFrame (cellOver (Generic K ι n) y) ∧
      (aeval (R := K) y).toRingHom = algebraMap (CellRing K ι n) (Generic K ι n) := by
  let F := CellField K ι n
  let E := Generic K ι n
  let f := IsScalarTower.toAlgHom K F E
  let y := f ∘ cellVariables K ι n
  refine ⟨y,(cellVariables_independent K ι n).map f.injective.injOn,?_,?_⟩
  · apply cellFrame_congr
    intro t
    rw [cellOver_strict,cellOver_strict,Algebra.algebraMap_self_apply]
    rfl
  ext
  · rename_i c
    change aeval (R := K) y (C c) = algebraMap (CellRing K ι n) E (C c)
    rw [aeval_C]
    exact IsScalarTower.algebraMap_apply K (CellRing K ι n) E c
  · rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X,
      IsScalarTower.algebraMap_apply (CellRing K ι n) F E]
    rfl

end ThreePlane.Profile
