module

public import ThreeGlobal.PairBlocksChart
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Regularity at a pair centered on the pivot chart

When the pivot size equals the rank at a field-valued reference point,
the chosen point lies on the zero section. Hence a chart stalk which
is a domain of dimension at most one is regular and principal.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Pair

open Matrix

section Rank

variable {i : Vertex} {L : Type} [Field L]

/-- A nonzero residual entry would enlarge the invertible minor by one. -/
theorem Coordinates.z_eq_zero (x : Coordinates i L)
    (h : x.patch.Y.rank ≤ Fintype.card i.P) : x.Z = 0 := by
  have hh : x.diagonal.rank ≤ Fintype.card i.P := by
    rw [← x.normalize]
    exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans h)
  ext q r
  by_contra hn
  let f := Sum.map (id : i.P → i.P) (fun _ : Unit => q)
  let g := Sum.map (id : i.P → i.P) (fun _ : Unit => r)
  have hd : (x.diagonal.submatrix f g).det ≠ 0 := by
    rw [diagonal, fromBlocks_submatrix_sumMap]
    change (fromBlocks (1 : Matrix i.P i.P L) 0 0
      (x.Z.submatrix (fun _ : Unit => q) (fun _ : Unit => r))).det ≠ 0
    rw [det_fromBlocks_zero₂₁, det_one, one_mul, det_unique]
    exact hn
  have hb := (rank_submatrix_le x.diagonal f g).trans hh
  rw [rank_of_det_ne_zero hd, Fintype.card_sum, Fintype.card_unit] at hb
  exact Nat.not_succ_le_self _ hb

theorem Patch.z_eq_zero (x : Patch i L) (h : x.Y.rank ≤ Fintype.card i.P) :
    x.coordinates.Z = 0 :=
  x.coordinates.z_eq_zero (by rwa [x.patch_coordinates])

end Rank

variable {d : Diagram} [Fintype d.V] (K : Type) [Field K] {L : Type} [Field L] [Algebra K L]

/-- The selected pivots have full rank at the reference pair. -/
def Centered (p : Pairs d L) : Prop :=
  ∀ v, (p.graph v).Y.rank ≤ Fintype.card (d.vertex v).P

theorem chart_var_mem (p : Pairs d L) (h : Centered p) (j : ZIndex d) :
    var (system d K) j ∈ RingHom.ker (chartMap K p).toRingHom := by
  rw [RingHom.mem_ker]
  change chartMap K p (var (system d K) j) = 0
  rw [chartMap_var]
  exact congrArg (fun M => M j.2.1 j.2.2) ((p.graph j.1).z_eq_zero (h j.1))

instance chartMap_ker_prime (p : Pairs d L) :
    (RingHom.ker (chartMap K p).toRingHom).IsPrime :=
  RingHom.ker_isPrime _

/-- The local ring at the reference prime in the homogeneous presentation. -/
abbrev ChartStalk (p : Pairs d L) :=
  Localization.AtPrime (RingHom.ker (chartMap K p).toRingHom)

variable [Finite d.A] (p : Pairs d L) [IsDomain (ChartStalk K p)]
    [Ring.KrullDimLE 1 (ChartStalk K p)]

theorem regular_at_chart (h : Centered p) : IsRegularLocalRing (ChartStalk K p) :=
  regular_at_pair_of_normal (system d K) (RingHom.ker (chartMap K p).toRingHom)
    (chart_var_mem K p h)

theorem principal_at_chart (h : Centered p) : IsPrincipalIdealRing (ChartStalk K p) :=
  principal_at_pair_of_normal (system d K) (RingHom.ker (chartMap K p).toRingHom)
    (chart_var_mem K p h)

theorem principal_maximal_at_chart (h : Centered p) :
    (IsLocalRing.maximalIdeal (ChartStalk K p)).IsPrincipal := by
  have := principal_at_chart K p h
  exact IsPrincipalIdealRing.principal _

end ThreePlane.Pair
