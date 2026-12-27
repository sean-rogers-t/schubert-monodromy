module

public import ThreeGlobal.PairArm
public import ThreeGlobal.PairLiftsOver
public import ThreeGlobal.MovingFlags

/-!
# Exact intersection ranks at a divisor, over arbitrary field extensions

Take a frame of the given plane, then extend to a field carrying
divisorial frames of the specified flags. The ranks of the matrices
obtained by testing the original frame against the row blocks are
unchanged by extending the field.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Pair

open AlgebraicGeometry CategoryTheory MvPolynomial Schubert.Descent Module
open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Trait ThreePlane.Moving

variable {K L ι S : Type} [Field K] [Field L] [Algebra K L] [CommRing S]
  [CharZero K] [Fintype ι] {k n m : ℕ} {a : ι → Fin k → ℕ}
  {x : ↥(strictIndices ι n) → L}

/-- Exactness over the field of the assigned solution, regardless
of its transcendence degree or algebraic closedness. -/
theorem cellPlane_exact (s : Shape a n m)
    (p : ∃ H, Solution (geometricCell K ι n) a m H)
    (ht : (aeval (R := K) x).ker.height = 1)
    (Q : Plane L (Fin n) (Fin 0) m)
    (h : RowCuts (baseRows (universalRows K n a m) (aeval (R := K) x).toRingHom)
      (Grass.raw Q)) :
    ExactPlane a m (cellOver L x) (Grass.raw Q) := by
  obtain ⟨Ω,_,_,_,_,g,_,_,d,_,_,hs⟩ := exists_big_flags s p ht
  unfold AtFlags specRing at hs
  rw [Spec.preimage_map] at hs
  let R := baseRows (universalRows K n a m) (aeval (R := K) x).toRingHom
  have hg : RowSpans g a m (baseRows R (algebraMap L Ω)) := hs
  have hΩ := (rowCuts_field_iff hg (raw_local_rank s.size _)).mp
    (raw_rowCuts_map h (algebraMap L Ω))
  obtain ⟨X,hx⟩ := raw_matrix s.size Q
  have hxe := raw_matrix_map hx (algebraMap L Ω)
  have hL : RowSpans (cellFrame (cellOver L x)) a m R := rowSpans_aeval x a m
  refine ⟨raw_local_rank s.size _, fun i j => ?_⟩
  let M := Matrix.of (R (i,j)) * X
  have hr := rowSpans_rank (P := R) (ρ := algebraMap L Ω) hg hxe hΩ.1
    (exact_ranks s d hΩ) (i,j)
  have hd : (M.map (algebraMap L Ω)).rank ≤ M.rank :=
    rank_le_of_local (ρ := algebraMap L Ω) (RingHom.id L) M
  have hv := rank_of_row_span (hL (i,j)) hx
  rw [Solution.subspaces, raw_local_rank s.size] at hv
  have hl := ((rowCuts_field_iff hL (raw_local_rank s.size Q)).mp h).2 i j
  change (M.map (algebraMap L Ω)).rank = k - (j.val + 1) at hr
  change M.rank + finrank L ↥(Grass.raw Q ⊓ steps (cellFrame (cellOver L x)) a m i j) = k at hv
  omega

variable {b : Spec ↧(CellRing K ι n)} [Algebra (Ring b) S] [Algebra (Ring b) L]

theorem chartPlane_exact_at (s : Shape a n m)
    (p : ∃ H, Solution (geometricCell K ι n) a m H)
    (ht : (aeval (R := K) x).ker.height = 1)
    (he : point b L = Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom))
    (C : Chart (schubertMap K n m a) b S) (π : S →ₐ[Ring b] L) :
    ExactPlane a m (cellOver L x) (chartPlane C π) :=
  cellPlane_exact s p ht (testPlane C π.toRingHom) (chartPlane_cuts he C π)

variable (E : Type) [Field E] [Algebra L E] [Algebra K E] [IsScalarTower K L E]
  [Algebra (Ring b) E] [IsScalarTower (Ring b) L E]

/-- Exactness at the assigned plane after arbitrary extension of the
field of the height-one flag point. -/
theorem chartPlane_exact (s : Shape a n m)
    (p : ∃ H, Solution (geometricCell K ι n) a m H)
    (ht : (aeval (R := K) x).ker.height = 1)
    (he : point b L = Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom))
    (C : Chart (schubertMap K n m a) b S) (π : S →ₐ[Ring b] L) :
    ExactPlane a m (cellOver E (algebraMap L E ∘ x)) (chartPlane C (overPoint E π)) := by
  apply chartPlane_exact_at s p _ (point_extend E he) C (overPoint E π)
  rw [aeval_extend, RingHom.ker_comp_of_injective _ (algebraMap L E).injective]
  exact ht

end ThreePlane.Pair
