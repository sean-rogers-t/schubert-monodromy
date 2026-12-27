module

public import ThreeGlobal.PairLiftsChart
public import ThreeGlobal.PairLiftsTensor

/-!
# Pointed lifts of the ordered-pair stalk

A single lift of the flag coordinates extends uniquely to the affine
base stalk. The two chart points over this map correspond independently
to Grassmannian planes satisfying the row equations. Their common
reduction is imposed by the actual special points of the chart.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Pair

open AlgebraicGeometry CategoryTheory MvPolynomial Schubert.Descent
open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Trait
open scoped TensorProduct

variable {K L ι S A B : Type} [Field K] [Field L] [Algebra K L] [CommRing S]
  [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {k n m : ℕ} {a : ι → Fin k → ℕ}
  {x : ↥(strictIndices ι n) → L}
  {b : Spec ↧(CellRing K ι n)} [Algebra (Ring b) S]

/-- Use the scalar action coming from the common flag base. -/
local instance cellPairAlgebra : Algebra K (S ⊗[Ring b] S) := pairAlgebra K b S

/-- Read the strict lower entries on a test of the total pair algebra. -/
def flagTuple (φ : S ⊗[Ring b] S →+* A) : ↥(strictIndices ι n) → A :=
  fun t => φ (algebraMap (Ring b) (S ⊗[Ring b] S) (baseGerm b (X t)))

theorem tuple_aeval (φ : S ⊗[Ring b] S →ₐ[K] A) :
    (φ.toRingHom.comp (algebraMap (Ring b) (S ⊗[Ring b] S))).comp (baseGerm b) =
      (aeval (R := K) (flagTuple φ.toRingHom)).toRingHom :=
  MvPolynomial.ringHom_ext
    (fun r => (φ.commutes r).trans (aeval_C (flagTuple φ.toRingHom) r).symm)
    (fun t => (aeval_X (flagTuple φ.toRingHom) t).symm)

variable [Algebra (Ring b) L]
  (he : point b L = Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom))
  (C : Chart (schubertMap K n m a) b S)
  (π ρ : S →ₐ[Ring b] L) (w : A →ₐ[K] L)

/-- The assigned pair evaluated as a map over the original coefficient field. -/
def pairValue : S ⊗[Ring b] S →ₐ[K] L where
  toRingHom := (tensorPair π ρ).toRingHom
  commutes' r := ((tensorPair π ρ).commutes _).trans
    ((DFunLike.congr_fun (germ_point he) (MvPolynomial.C r)).trans (aeval_C x r))

/-- The assigned pair as a local test algebra. -/
abbrev stalkValue := localAugment (pairValue he π ρ)

include he in
theorem chartPlane_cuts :
    RowCuts (baseRows (universalRows K n a m) (aeval (R := K) x).toRingHom)
      (chartPlane C π) := by
  have hc := chart_cuts C π.toRingHom
  have hf : π.toRingHom.comp (algebraMap (Ring b) S) = algebraMap (Ring b) L :=
    π.comp_algebraMap
  rw [hf, germ_point he] at hc
  exact hc

include he in
theorem chartPlane_solution (hn : n = k + m) :
    Solution (cellFrame (cellOver L x)) a m (chartPlane C π) :=
  (rowCuts_field_iff (rowSpans_aeval (K := K) x a m)
    (raw_local_rank hn (testPlane C π.toRingHom))).mp (chartPlane_cuts he C π)

include he in
theorem tuple_reduction (z : Pointed (tensorPair π ρ).toRingHom w) :
    w ∘ flagTuple z.val.toRingHom = x := by
  funext t
  change ((w.toRingHom.comp z.val.toRingHom).comp
    (algebraMap (Ring b) (S ⊗[Ring b] S))) (baseGerm b (X t)) = x t
  rw [z.property]
  refine ((tensorPair π ρ).commutes _).trans ?_
  exact (DFunLike.congr_fun (germ_point he) (X t)).trans (aeval_X x t)

include he in
/-- Read off all the data of the pointed geometric lift. -/
def toPlaneLifts (z : Pointed (tensorPair π ρ).toRingHom w) :
    PlaneLifts a m x (chartPlane C π) (chartPlane C ρ) w where
  y := flagTuple z.val.toRingHom
  left := testPlane C (firstMap z.val.toRingHom)
  right := testPlane C (secondMap z.val.toRingHom)
  base := tuple_reduction he π ρ w z
  leftCut := by
    have hc := chart_cuts C (firstMap z.val.toRingHom)
    rw [firstMap_base, tuple_aeval] at hc
    exact hc
  rightCut := by
    have hc := chart_cuts C (secondMap z.val.toRingHom)
    rw [secondMap_base, tuple_aeval] at hc
    exact hc
  leftRed := by
    rw [← testPlane_map, ← firstMap_comp, z.property, firstMap_pair]
    rfl
  rightRed := by
    rw [← testPlane_map, ← secondMap_comp, z.property, secondMap_pair]
    rfl

theorem toPlaneLifts_injective :
    Function.Injective (toPlaneLifts he C π ρ w) := by
  intro z z' hz
  have hy : flagTuple z.val.toRingHom = flagTuple z'.val.toRingHom :=
    congrArg PlaneLifts.y hz
  have hu : z.val.toRingHom.comp (algebraMap (Ring b) (S ⊗[Ring b] S)) =
      z'.val.toRingHom.comp (algebraMap (Ring b) (S ⊗[Ring b] S)) := by
    apply germ_ext
    rw [tuple_aeval, tuple_aeval, hy]
  apply Subtype.ext
  apply AlgHom.toRingHom_injective
  apply pair_map_ext
  · apply chart_inj C
    · rw [firstMap_base, firstMap_base]
      exact hu
    exact congrArg PlaneLifts.left hz
  · apply chart_inj C
    · rw [secondMap_base, secondMap_base]
      exact hu
    exact congrArg PlaneLifts.right hz

include he in
theorem common_base_lift [IsLocalHom w] (y : ↥(strictIndices ι n) → A)
    (hy : w ∘ y = x) :
    ∃ u : Ring b →+* A, u.comp (baseGerm b) = (aeval (R := K) y).toRingHom ∧
      w.toRingHom.comp u = algebraMap (Ring b) L := by
  have : IsLocalHom w.toRingHom := ⟨fun s => (isUnit_map_iff w s).mp⟩
  apply germ_lift
  rw [germ_point he]
  change (w.comp (aeval (R := K) y)).toRingHom = _
  rw [comp_aeval]
  exact congrArg (fun t => (aeval (R := K) t).toRingHom) hy

/-- Lift a plane over the chosen base map. Compatibility of the plane
with its special value implies compatibility of the whole chart map. -/
theorem pointed_plane_lift (u : Ring b →+* A)
    (hu : w.toRingHom.comp u = algebraMap (Ring b) L)
    (Q : Plane A (Fin n) (Fin 0) m)
    (hq : RowCuts (baseRows (universalRows K n a m) (u.comp (baseGerm b))) (Grass.raw Q))
    (hr : Grass.raw (mapPlane w.toRingHom Q) = chartPlane C π) :
    ∃ φ : S →+* A, φ.comp (algebraMap (Ring b) S) = u ∧ testPlane C φ = Q ∧
      w.toRingHom.comp φ = π.toRingHom := by
  obtain ⟨φ, hφ, heq⟩ := chart_surj C u Q hq
  refine ⟨φ, hφ, heq, chart_inj C ?_ ?_⟩
  · rw [RingHom.comp_assoc, hφ, hu]
    exact π.comp_algebraMap.symm
  rw [testPlane_map, heq]
  exact Grass.raw_injective hr

theorem toPlaneLifts_surjective [IsLocalHom w] :
    Function.Surjective (toPlaneLifts he C π ρ w) := by
  intro z
  obtain ⟨u, hu, hw⟩ := common_base_lift he w z.y z.base
  obtain ⟨α, ha, hleft, hπ⟩ :=
    pointed_plane_lift C π w u hw z.left (by rw [hu]; exact z.leftCut) z.leftRed
  obtain ⟨β, hb, hright, hρ⟩ :=
    pointed_plane_lift C ρ w u hw z.right (by rw [hu]; exact z.rightCut) z.rightRed
  obtain ⟨φ, hf, hs, hφ⟩ := pair_map_exists u α β ha hb
  have hm : (φ.comp (algebraMap (Ring b) (S ⊗[Ring b] S))).comp (baseGerm b) =
      (aeval (R := K) z.y).toRingHom := by rw [hφ, hu]
  let ψ : S ⊗[Ring b] S →ₐ[K] A :=
    { toRingHom := φ
      commutes' := fun r => (DFunLike.congr_fun hm (MvPolynomial.C r)).trans (aeval_C z.y r) }
  have hv : w.toRingHom.comp φ = (tensorPair π ρ).toRingHom := by
    apply pair_map_ext
    · rw [firstMap_comp, hf, hπ, firstMap_pair]
    rw [secondMap_comp, hs, hρ, secondMap_pair]
  refine ⟨⟨ψ, hv⟩, PlaneLifts.ext ?_ ?_ ?_⟩
  · funext t
    exact (DFunLike.congr_fun hm (X t)).trans (aeval_X z.y t)
  · change testPlane C (firstMap φ) = z.left
    rw [hf, hleft]
  change testPlane C (secondMap φ) = z.right
  rw [hs, hright]

/-- Pointed maps from the affine pair algebra are exactly the pairs
of incident summands with their shared flag coordinates. -/
def pairLifts [IsLocalHom w] :
    Pointed (tensorPair π ρ).toRingHom w ≃ PlaneLifts a m x (chartPlane C π) (chartPlane C ρ) w :=
  Equiv.ofBijective (toPlaneLifts he C π ρ w)
    ⟨toPlaneLifts_injective he C π ρ w, toPlaneLifts_surjective he C π ρ w⟩

/-- The same description represents lifts from the actual local ring. -/
def stalkLifts [IsLocalHom w] :
    Pointed (localValue (tensorPair π ρ).toRingHom) w ≃
      PlaneLifts a m x (chartPlane C π) (chartPlane C ρ) w :=
  (localEquiv (tensorPair π ρ).toRingHom w).trans (pairLifts he C π ρ w)

variable {w} {w' : B →ₐ[K] L} [IsLocalHom w] [IsLocalHom w']

theorem pairLifts_natural (z : Pointed (tensorPair π ρ).toRingHom w)
    (f : A →ₐ[K] B) (hf : w'.comp f = w) :
    pairLifts he C π ρ w' (z.map f hf) = (pairLifts he C π ρ w z).map f hf := by
  apply PlaneLifts.ext
  · rfl
  · exact testPlane_map C (firstMap z.val.toRingHom) f.toRingHom
  exact testPlane_map C (secondMap z.val.toRingHom) f.toRingHom

theorem stalkLifts_natural (z : Pointed (localValue (tensorPair π ρ).toRingHom) w)
    (f : A →ₐ[K] B) (hf : w'.comp f = w) :
    stalkLifts he C π ρ w' (z.map f hf) = (stalkLifts he C π ρ w z).map f hf :=
  pairLifts_natural he C π ρ (restrictLift z) f hf

end ThreePlane.Pair
