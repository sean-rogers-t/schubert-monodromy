module

public import ThreeGlobal.BranchArrowSignPivot

/-!
# A pair over the secant ring from two lifts of the first packet
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover ThreePlane.Affine

namespace PacketChart
open Branch

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R]
    [Algebra K L] [Algebra K E] [Algebra K R] {n : ℕ}

open TrivSqZeroExt
variable {r : VectorZ ι n} (g : PacketChart K r)

abbrev Panels (ι : Type) (n : ℕ) (R : Type) :=
  ∀ b : ArmArrow ι n, Matrix (Fin (armDim (armTarget b))) (Fin (armDim (armSource b))) R

theorem point_map (p : Pairs g.diagram R) {A : Type} [CommRing A] [Algebra K A]
    (f : R →ₐ[K] A) (l) :
    g.point (p.map f.toRingHom) l = fun v => (g.point p l v).map f := by
  funext v
  cases l
  · exact (Matrix.map_add _ (map_add f) _ _).symm
  rfl

theorem packetAt_map (p : Pairs g.diagram R) (f : R →ₐ[K] E) (l) :
    g.packetAt (p.map f.toRingHom) l = g.evalAt (g.point p l) f := by
  rw [packetAt, g.point_map]

theorem preserve_joint {ar : ι → Arrows n L}
    (f t : R →ₐ[K] L) (joint : ∀ x y, f x = f y → t x = t y → x = y)
    (M : Panels ι n R) (hf : ∀ b, (M b).map f = matrixOf ar b)
    (ht : ∀ b, (M b).map t = matrixOf ar b)
    (U : g.Graphs R) (hU : preserved ar (g.evalAt U f)) (hV : preserved ar (g.evalAt U t))
    (b : ArmArrow ι n) :
    GraphCarries ((g.gauge (armSource b)).arrow (g.gauge (armTarget b)) (M b))
      (U (armSource b)) (U (armTarget b)) := by
  let i := g.gauge (armSource b)
  let k := g.gauge (armTarget b)
  let N := i.arrow k (M b)
  let X := U (armSource b)
  let Y := U (armTarget b)
  have e (j : R →ₐ[K] L) (hm : (M b).map j = matrixOf ar b)
      (h : preserved ar (g.evalAt U j)) :
      (N.toBlocks₂₁ + N.toBlocks₂₂ * X).map j =
        (Y * (N.toBlocks₁₁ + N.toBlocks₁₂ * X)).map j := by
    have a := (i.carries_iff k _ (X.map j) (Y.map j)).mp (h b)
    rw [← hm, Gauge.arrow_map, graphCarries_iff] at a
    rw [Matrix.map_add _ (map_add j), Matrix.map_mul, Matrix.map_mul, Matrix.map_add _ (map_add j),
      Matrix.map_mul]
    exact a
  apply (graphCarries_iff _ _ _).mpr
  exact Matrix.ext fun r s => joint _ _ (congrFun (congrFun (e f (hf b) hU) r) s)
    (congrFun (congrFun (e t (ht b) hV) r) s)

theorem pair_from_lifts {ar : ι → Arrows n L}
    (f t : R →ₐ[K] L) (joint : ∀ x y, f x = f y → t x = t y → x = y)
    (ρ : R →ₐ[K] E) [IsLocalHom ρ] (M : Panels ι n R)
    (hf : ∀ b, (M b).map f = matrixOf ar b)
    (ht : ∀ b, (M b).map t = matrixOf ar b)
    (U W : g.Graphs R)
    (hU : preserved ar (g.evalAt U f)) (hV : preserved ar (g.evalAt U t))
    (hW : preserved ar (g.evalAt W f)) (hZ : preserved ar (g.evalAt W t))
    (pivot : g.Pivoted (fun v => (U v).map ρ) (fun v => (W v).map ρ)) :
    ∃ p : Pairs g.diagram R, g.point p true = U ∧ g.point p false = W ∧
      (∀ b, g.arrowsAt p b = M b) ∧ Centered (p.map ρ.toRingHom) := by
  have pi (v) : IsUnit (W v - U v).toBlocks₁₁ := by
    rw [Matrix.isUnit_iff_isUnit_det, ← isUnit_map_iff ρ]
    change IsUnit (ρ.toRingHom (W v - U v).toBlocks₁₁.det)
    rw [ρ.toRingHom.map_det, ← Matrix.isUnit_iff_isUnit_det]
    change IsUnit ((W v - U v).map ρ).toBlocks₁₁
    rw [Matrix.map_sub _ (map_sub ρ)]
    exact (pivot v).1
  let patch (v : ArmVertex ι n) : Patch (g.gauge v).vertex R := ⟨U v,W v-U v,pi v⟩
  let N (b : ArmArrow ι n) := (g.gauge (armSource b)).arrow (g.gauge (armTarget b)) (M b)
  have keep (b : ArmArrow ι n) :
      Preserves (patch (armSource b)) (patch (armTarget b)) (N b) := by
    refine ⟨g.preserve_joint f t joint M hf ht U hU hV b, ?_⟩
    dsimp only [patch]
    rw [add_sub_cancel,add_sub_cancel]
    exact g.preserve_joint f t joint M hf ht W hW hZ b
  let p : Pairs g.diagram R := ⟨patch,N,keep⟩
  refine ⟨p, rfl, funext fun v => add_sub_cancel _ _, ?_, ?_⟩
  · intro b
    exact Gauge.unarrow_arrow _ _ _
  intro v
  change ((W v-U v).map ρ).rank ≤ _
  rw [Matrix.map_sub _ (map_sub ρ)]
  exact (pivot v).2

theorem stopped_iff (p : Pairs g.diagram (Dual E)) (l : Bool) :
    g.moves p l = 0 ↔ ∀ v i j, snd (g.point p l v i j) = 0 := by
  let u := p.map (Branch.base K E).toRingHom
  let a := inlAlgHom K E E
  let q := u.map a.toRingHom
  constructor
  · intro h
    have e (v) : g.projectAt p l v = g.projectAt q l v := by
      rw [show q = _ from rfl,g.project_map,show u = _ from rfl,g.project_map]
      apply Matrix.ext
      intro i j
      apply TrivSqZeroExt.ext
      · rfl
      exact (congrFun (congrFun (congrFun h v) i) j)
    intro v i j
    rw [← g.project_recovers,e,g.project_recovers,show q = _ from rfl,g.point_map]
    rfl
  intro h
  have e : g.point p l = g.point q l := by
    rw [show q = _ from rfl,g.point_map,show u = _ from rfl,g.point_map]
    funext v
    apply Matrix.ext
    intro i j
    apply TrivSqZeroExt.ext
    · rfl
    exact h v i j
  funext v
  have a' : g.projectAt p l v = g.projectAt q l v :=
    congrArg (fun X => g.splitProj X v) e
  rw [moves,a',show q = _ from rfl,g.project_map]
  rfl

end PacketChart

end ThreePlane.Exchange
