module

public import ThreeGlobal.PairBlocksEntries
public import ThreeGlobal.PairSection

/-!
# A polynomial algebra presenting the graph-pair chart

Take polynomial coefficients in the free entries. Over this coefficient
ring impose homogeneous linear relations on the Schur complement entries.
The pivot conditions will select an open subfunctor of the quotient.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Pair

open MvPolynomial

/-- The polynomial algebra of free coordinates. -/
abbrev CoeffRing (d : Diagram) (K : Type) [CommRing K] := MvPolynomial (FreeIndex d) K

variable {d : Diagram} {K R S : Type} [CommRing K] [CommRing R] [CommRing S] [Fintype d.V]

/-- The coefficient of a Z variable is the residual on its coordinate vector. -/
def system (d : Diagram) [Fintype d.V] (K : Type) [CommRing K] :
    EqIndex d → ZIndex d → CoeffRing d K :=
  fun j i => residual (X : FreeIndex d → CoeffRing d K)
    (Pi.basisFun (CoeffRing d K) (ZIndex d) i) j

/-- Before the pivot determinants are inverted. -/
abbrev PairChart (d : Diagram) [Fintype d.V] (K : Type) [CommRing K] :=
  PairRing (system d K)

theorem system_map (u : CoeffRing d K →+* R) (j : EqIndex d) (i : ZIndex d) :
    u (system d K j i) = residual (u ∘ X) (Pi.basisFun R (ZIndex d) i) j := by
  classical
  rw [system, residual_map]
  have h : u ∘ Pi.basisFun (CoeffRing d K) (ZIndex d) i = Pi.basisFun R (ZIndex d) i := by
    funext k
    simp only [Function.comp_apply, Pi.basisFun_apply, Pi.single_apply]
    split <;> simp
  rw [h]

theorem system_eval (u : CoeffRing d K →+* R) (z : ZIndex d → R) (j : EqIndex d) :
    (∑ i, u (system d K j i) * z i) = residual (u ∘ X) z j := by
  have h := congrArg (residual (u ∘ X)) ((Pi.basisFun R (ZIndex d)).sum_repr z)
  rw [map_sum] at h
  have hh := congrFun h j
  simp only [Pi.basisFun_repr, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hh
  simp_rw [system_map, mul_comm _ (z _)]
  exact hh

/-- The coefficient inclusion into the quotient. -/
abbrev includeCoeff (d : Diagram) [Fintype d.V] (K : Type) [CommRing K] :=
  algebraMap (CoeffRing d K) (PairChart d K)

/-- The image of an independent parameter in the quotient. -/
def freeVar (d : Diagram) [Fintype d.V] (K : Type) [CommRing K] (i : FreeIndex d) :
    PairChart d K := includeCoeff d K (X i)

/-- One basic-open condition per pivot. -/
def pivotDet (d : Diagram) [Fintype d.V] (K : Type) [CommRing K] (v : d.V) :
    PairChart d K := (pivotBlock (freeVar d K) v).det

theorem pivotDet_map (f : PairChart d K →+* R) (v : d.V) :
    f (pivotDet d K v) = (pivotBlock (f ∘ freeVar d K) v).det := by
  rw [pivotDet, f.map_det]
  rfl

theorem system_vanish (f : PairChart d K →+* R) :
    residual (f ∘ freeVar d K) (f ∘ var (system d K)) = 0 := by
  funext j
  have h := congrArg f (pair_relation (system d K) j)
  rw [map_sum, map_zero] at h
  simp only [map_mul] at h
  change residual (f.comp (includeCoeff d K) ∘ X) (f ∘ var (system d K)) j = 0
  rw [← system_eval (f.comp (includeCoeff d K))]
  exact h

variable [Algebra K R] [Algebra K S]

/-- Algebra maps out of the chart ring agree if they agree on both kinds of variables. -/
theorem chart_ext {f g : PairChart d K →ₐ[K] R}
    (hu : ∀ i, f (freeVar d K i) = g (freeVar d K i))
    (hz : ∀ i, f (var (system d K) i) = g (var (system d K) i)) : f = g := by
  apply AlgHom.toRingHom_injective
  refine pair_ring_ext (system d K) ?_ hz
  have h : f.toRingHom.comp (includeCoeff d K) = g.toRingHom.comp (includeCoeff d K) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) hu
    have he := (f.commutes c).trans (g.commutes c).symm
    rw [IsScalarTower.algebraMap_apply K (CoeffRing d K) (PairChart d K)] at he
    exact he
  exact DFunLike.congr_fun h

/-- Specialize the polynomial quotient at any simultaneous pair. -/
theorem exists_chart_map (K : Type) [CommRing K] [Algebra K R] (p : Normal d R) :
    ∃ f : PairChart d K →ₐ[K] R,
      (∀ i, f (freeVar d K i) = p.freeEntry i) ∧
      (∀ i, f (var (system d K) i) = p.zEntry i) := by
  let u := (aeval (R := K) p.freeEntry).toRingHom
  have hu : u ∘ X = p.freeEntry := funext fun i => aeval_X _ i
  have hz (j) : ∑ i, u (system d K j i) * p.zEntry i = 0 := by
    rw [system_eval, hu, Normal.residual_zero]
    rfl
  obtain ⟨f,hf,hz'⟩ := exists_pair_map (system d K) u p.zEntry hz
  have hc (c : K) : f (algebraMap K (PairChart d K) c) = algebraMap K R c := by
    rw [IsScalarTower.algebraMap_apply K (CoeffRing d K) (PairChart d K), hf]
    exact aeval_C _ c
  refine ⟨{ f with commutes' := hc }, fun i => ?_, hz'⟩
  exact (hf (X i)).trans (congrFun hu i)

variable (K : Type) [CommRing K] [Algebra K R]

def chartMap (p : Pairs d R) : PairChart d K →ₐ[K] R :=
  (exists_chart_map K p.normal).choose

theorem chartMap_free (p : Pairs d R) (i : FreeIndex d) :
    chartMap K p (freeVar d K i) = p.normal.freeEntry i :=
  (exists_chart_map K p.normal).choose_spec.1 i

theorem chartMap_var (p : Pairs d R) (i : ZIndex d) :
    chartMap K p (var (system d K) i) = p.normal.zEntry i :=
  (exists_chart_map K p.normal).choose_spec.2 i

theorem chartMap_injective : Function.Injective (chartMap (d := d) K (R := R)) := by
  intro p q h
  apply (normalEquiv d R).injective
  apply Normal.entry_ext
  · funext i
    exact (chartMap_free K p i).symm.trans (by rw [h]; exact chartMap_free K q i)
  · funext i
    exact (chartMap_var K p i).symm.trans (by rw [h]; exact chartMap_var K q i)

theorem chartMap_map [Algebra K S] (f : R →ₐ[K] S) (p : Pairs d R) :
    chartMap K (p.map f.toRingHom) = f.comp (chartMap K p) := by
  have he : (p.map f.toRingHom).normal = p.normal.map f.toRingHom :=
    normalEquiv_map _ _
  apply chart_ext
  · intro i
    rw [chartMap_free, he, Normal.freeEntry_map, AlgHom.comp_apply, chartMap_free]
    rfl
  · intro i
    rw [chartMap_var, he, Normal.zEntry_map, AlgHom.comp_apply, chartMap_var]
    rfl

theorem chartMap_pivot (p : Pairs d R) (v : d.V) :
    IsUnit (chartMap K p (pivotDet d K v)) := by
  have h : (chartMap K p).toRingHom ∘ freeVar d K = p.normal.freeEntry :=
    funext (chartMap_free K p)
  change IsUnit ((chartMap K p).toRingHom (pivotDet d K v))
  rw [pivotDet_map, h, ← Matrix.isUnit_iff_isUnit_det]
  exact p.normal.free.property v

theorem chartMap_surjective (f : PairChart d K →ₐ[K] R)
    (h : ∀ v, IsUnit (f (pivotDet d K v))) : ∃ p : Pairs d R, chartMap K p = f := by
  have hp (v) : IsUnit (pivotBlock (f.toRingHom ∘ freeVar d K) v) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← pivotDet_map]
    exact h v
  let q := fromEntries (d := d) ⟨_, hp⟩ (f.toRingHom ∘ var (system d K))
    (system_vanish f.toRingHom)
  refine ⟨q.pairs, chart_ext ?_ ?_⟩
  · intro i
    rw [chartMap_free, Normal.normal_pairs]
    exact congrFun (fromEntries_free _ _ _) i
  · intro i
    rw [chartMap_var, Normal.normal_pairs]
    rfl

/-- The pivot open of the homogeneous linear presentation represents
the original pairs. Naturality is given by chartMap_map. -/
def chartEquiv (d : Diagram) [Fintype d.V] (K R : Type) [CommRing K] [CommRing R]
    [Algebra K R] :
    Pairs d R ≃ {f : PairChart d K →ₐ[K] R // ∀ v, IsUnit (f (pivotDet d K v))} :=
  Equiv.ofBijective (fun p => ⟨chartMap K p, chartMap_pivot K p⟩)
    ⟨fun _ _ h => chartMap_injective K (congrArg Subtype.val h), by
      intro f
      obtain ⟨p,hp⟩ := chartMap_surjective K f.val f.property
      exact ⟨p, Subtype.ext hp⟩⟩

theorem chartEquiv_apply (p : Pairs d R) : (chartEquiv d K R p).val = chartMap K p := rfl

end ThreePlane.Pair
