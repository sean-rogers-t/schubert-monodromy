module

public import ThreeGlobal.BranchCoreNonzero

/-!
# Integral graph projectors and invariance of specialization under chart changes
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open ThreePlane.Bridge ThreePlane.Affine ThreePlane.Frame

namespace PacketChart

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R] [Algebra K R]
    [Algebra K L] [Algebra K E] {n : ℕ} {r t : VectorZ ι n}
    {g : PacketChart K r} {h : PacketChart K t}


abbrev evalAt (g : PacketChart K r) (U : g.Graphs R) (j : R →ₐ[K] L) : Packet ι n L :=
  g.packet (fun v => (U v).map j)

def splitProj (g : PacketChart K r) (U : g.Graphs R) (v : ArmVertex ι n) :
    Matrix (Fin (armDim v)) (Fin (armDim v)) R :=
  ((g.gauge v).ofChart R * graphColumns (U v)) *
    (fromCols (1 : Matrix (g.Dom v) (g.Dom v) R)
      (0 : Matrix (g.Dom v) (g.Cod v) R) * (g.gauge v).toChart R)

theorem proj_map (U : g.Graphs R) (j : R →ₐ[K] L) (v) :
    (g.splitProj U v).map j = g.splitProj (fun w => (U w).map j) v := by
  have he : graphColumns ((U v).map j) = (graphColumns (U v)).map j := by
    ext i k
    cases i with
    | inl i => simp [graphColumns, Matrix.one_apply, apply_ite j]
    | inr i => rfl
  have hh : (fromCols (1 : Matrix (g.Dom v) (g.Dom v) R)
      (0 : Matrix (g.Dom v) (g.Cod v) R)).map j = fromCols 1 0 := by
    ext i k
    cases k <;> simp [Matrix.one_apply,apply_ite j]
  rw [splitProj,splitProj,Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,
    Gauge.ofChart_map,Gauge.toChart_map,hh,he]

theorem proj_mem (U : g.Graphs L) (v) (x) : g.splitProj U v *ᵥ x ∈ g.packet U v := by
  rw [splitProj,← mulVec_mulVec]
  exact ⟨_,rfl⟩

theorem proj_absorb (U V : g.Graphs R) (v) :
    g.splitProj U v * g.splitProj V v = g.splitProj U v := by
  rw [splitProj,splitProj,← Matrix.mul_assoc,Matrix.mul_assoc _ _ ((g.gauge v).ofChart R * _),
    Matrix.mul_assoc _ ((g.gauge v).toChart R),
    ← Matrix.mul_assoc ((g.gauge v).toChart R),Gauge.to_of,Matrix.one_mul,
    graphColumns_split,Matrix.mul_one]

theorem proj_fix (U : g.Graphs L) (v) (x) (hx : x ∈ g.packet U v) :
    g.splitProj U v *ᵥ x = x := by
  obtain ⟨z,rfl⟩ := hx
  rw [mulVecLin_apply,mulVec_mulVec,splitProj,Matrix.mul_assoc,
    Matrix.mul_assoc _ ((g.gauge v).toChart L),
    ← Matrix.mul_assoc ((g.gauge v).toChart L),Gauge.to_of,Matrix.one_mul,
    graphColumns_split,Matrix.mul_one]

theorem proj_le (U : g.Graphs L) (V : h.Graphs L) (v) :
    g.packet U v ≤ h.packet V v ↔ h.splitProj V v * g.splitProj U v = g.splitProj U v := by
  constructor
  · intro le
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec,proj_fix V _ _ (le (proj_mem U v _))]
  intro e x hx
  have a := proj_mem V v x
  have fix := proj_fix U v x hx
  convert a using 1
  exact (by rw [← fix,mulVec_mulVec,e])

theorem specialize_le (U : g.Graphs R) (V : h.Graphs R)
    (j : R →ₐ[K] L) (hj : Function.Injective j) (ρ : R →ₐ[K] E)
    (le : g.evalAt U j ≤ h.evalAt V j) : g.evalAt U ρ ≤ h.evalAt V ρ := by
  intro v
  have eq : h.splitProj V v * g.splitProj U v = g.splitProj U v := by
    have e := (proj_le _ _ v).mp (le v)
    rw [← proj_map, ← proj_map, ← Matrix.map_mul] at e
    exact Matrix.ext fun i k => hj (congrFun (congrFun e i) k)
  apply (proj_le _ _ v).mpr
  rw [← proj_map, ← proj_map, ← Matrix.map_mul,eq]

theorem specialize_eq (U : g.Graphs R) (V : h.Graphs R)
    (j : R →ₐ[K] L) (hj : Function.Injective j) (ρ : R →ₐ[K] E)
    (eq : g.evalAt U j = h.evalAt V j) : g.evalAt U ρ = h.evalAt V ρ :=
  le_antisymm (specialize_le U V j hj ρ eq.le) (specialize_le V U j hj ρ eq.ge)

end PacketChart

end ThreePlane.Exchange
