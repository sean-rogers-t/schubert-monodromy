module

public import ThreeGlobal.RealizeBase

/-!
# Identifying a projected fiber with its inner Schubert problem
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open ThreePlane.Frame Module Submodule

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {d q n k m : ℕ}
  {A M : Submodule K (Vector K d)} {a : ι → Fin k → ℕ}
  {w : ParameterRing K ι (Fin (q+n)) d →+* L}
  {z : Vector L n →ₗ[L] Vector L d}

def paddedSteps (n q m : ℕ) (a : ι → Fin k → ℕ) (i : ι) (j : Fin k) : Set (Fin (q+n)) :=
  {u | u.val < q + prescribedPivots m (a i) j}

def lowerRanks (_i : ι) (j : Fin k) : ℕ := j.val + 1

abbrev SchubertSet (w : ParameterRing K ι (Fin (q+n)) d →+* L)
    (A M : Submodule K (Vector K d)) (a : ι → Fin k → ℕ) (m : ℕ) :=
  ProjectedSet w A M (paddedSteps n q m a) lowerRanks k

structure Models (w : ParameterRing K ι (Fin (q+n)) d →+* L)
    (A M : Submodule K (Vector K d)) (z : Vector L n →ₗ[L] Vector L d)
    (x : ↥(strictIndices ι n) → L) : Prop where
  inj : Function.Injective z
  range : z.range = planeOver (constants w) M
  flags : ∀ i t, t ≤ n →
    overProjection w A M i {u | u.val < q+t} =
      (flag (cellFrame (cellOver L x) i) t).map z

theorem models_of_adapted {h : q+n ≤ d} {g : Vector L d ≃ₗ[L] Vector L d}
    (ad : Adapted (planeOver (constants w) A) (planeOver (constants w) M) h g z)
    {y : Short L ι d (q+n)} (hy : AlgebraicIndependent K y)
    (eq : ∀ i j, g (mix (fill y) i (Fin.castLE h j)) = col (entriesAt w) i j) :
    Models w A M z (innerCoordinates h y) := by
  refine ⟨ad.inj,ad.range,fun i t ht => ?_⟩
  unfold overProjection induced
  rw [unmix_flag h hy eq i (Nat.add_le_add_left ht q),ad.project _ i ht,inner_cell]

variable [Fintype ι] {x : ↥(strictIndices ι n) → L}

omit [Algebra K L] in
theorem Models.iff (model : Models w A M z x) (s : Shape a n m)
    (P : Submodule L (Vector L n)) :
    Solution (cellFrame (cellOver L x)) a m P ↔
      Projected w A M (paddedSteps n q m a) lowerRanks k (P.map z) := by
  have hit (i : ι) (j : Fin k) :
      finrank L ↥(P.map z ⊓ overProjection w A M i (paddedSteps n q m a i j)) =
      finrank L ↥(P ⊓ steps (cellFrame (cellOver L x)) a m i j) := by
    have le : prescribedPivots m (a i) j ≤ n := by
      unfold prescribedPivots
      have := s.size
      omega
    rw [paddedSteps,model.flags i _ le,← map_inf _ model.inj,map_dim model.inj]
    rfl
  constructor
  · rintro ⟨dp,rows⟩
    refine ⟨?_,(map_dim model.inj P).trans dp,fun i j => ?_⟩
    · rw [← model.range,LinearMap.range_eq_map]
      exact map_mono le_top
    rw [hit]
    exact rows i j
  intro p
  exact ⟨(map_dim model.inj P).symm.trans p.dim,fun i j => (p.rows i j).trans_eq (hit i j)⟩

def Models.equiv (model : Models w A M z x) (s : Shape a n m) :
    CellPoints x a m ≃ SchubertSet w A M a m := by
  let f : CellPoints x a m → SchubertSet w A M a m :=
    fun P => ⟨_,(model.iff s P.val).mp P.property⟩
  refine Equiv.ofBijective f ⟨fun P Q eq => ?_,fun D => ?_⟩
  · exact Subtype.ext (map_injective_of_injective model.inj (congrArg Subtype.val eq))
  have eq : (D.val.comap z).map z = D.val :=
    map_comap_eq_self (D.property.le.trans_eq model.range.symm)
  exact ⟨⟨D.val.comap z,(model.iff s (D.val.comap z)).mpr (by rw [eq]; exact D.property)⟩,Subtype.ext eq⟩

end ThreePlane.Exchange.Realize
