module

public import ThreeGlobal.BranchArrowSignLine
public import ThreeGlobal.BranchArrowSignLift

/-!
# The normal coordinate velocity depends linearly on the two projectors
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover ThreePlane.Affine

namespace Branch

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R]
    [Algebra K L] [Algebra K E] [Algebra K R] {n : ℕ}

open TrivSqZeroExt

variable {I J B : Type} {c : E}

structure Trend (c : E) (X Y Z : Matrix I J (Dual E)) : Prop where
  a : X.map fst = Y.map fst
  b : Z.map fst = Y.map fst
  d : X.map snd = Y.map snd + c • Z.map snd

namespace Trend

variable {X Y Z : Matrix I J (Dual E)} {P Q U : Matrix J B (Dual E)}

theorem constant (X : Matrix I J (Dual E)) (h : X.map snd = 0) : Trend c X X X :=
  ⟨rfl,rfl,by rw [h,smul_zero,add_zero]⟩

theorem mul [Fintype J] (h : Trend c X Y Z) (k : Trend c P Q U) :
    Trend c (X*P) (Y*Q) (Z*U) := by
  have m (A : Matrix I J (Dual E)) (B : Matrix J B (Dual E)) :
      (A*B).map fst = A.map fst * B.map fst :=
    show (A*B).map (base E E) = _ from Matrix.map_mul
  refine ⟨by rw [m,m,h.a,k.a], by rw [m,m,h.b,k.b],?_⟩
  simp only [change_mul,h.a,k.a,h.b,k.b,h.d,k.d,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul,smul_add]
  abel

theorem sub {P Q U : Matrix I J (Dual E)} (h : Trend c X Y Z) (k : Trend c P Q U) :
    Trend c (X-P) (Y-Q) (Z-U) := by
  have m (A B : Matrix I J (Dual E)) : (A-B).map fst = A.map fst - B.map fst :=
    Matrix.map_sub _ (map_sub (base E E)) _ _
  have n (A B : Matrix I J (Dual E)) : (A-B).map snd = A.map snd - B.map snd :=
    Matrix.map_sub _ (map_sub (sndHom E E)) _ _
  refine ⟨by rw [m,m,h.a,k.a], by rw [m,m,h.b,k.b],?_⟩
  rw [n,n,n,h.d,k.d,smul_sub]
  abel

theorem reindex (h : Trend c X Y Z) (i : B → I) {D : Type} (j : D → J) :
    Trend c (X.submatrix i j) (Y.submatrix i j) (Z.submatrix i j) :=
  ⟨congrArg (fun A => A.submatrix i j) h.a,
    congrArg (fun A => A.submatrix i j) h.b,
    congrArg (fun A => A.submatrix i j) h.d⟩

theorem inverse [Fintype I] [DecidableEq I] {X Y Z : (Matrix I I (Dual E))ˣ}
    (h : Trend c X.val Y.val Z.val) : Trend c (X⁻¹).val (Y⁻¹).val (Z⁻¹).val := by
  let T (M : (Matrix I I (Dual E))ˣ) := Units.map
    ((base E E).toRingHom.mapMatrix.toMonoidHom) M
  have m (M) : (T M).val = M.val.map fst := rfl
  have n (M) : ((T M)⁻¹).val = (M⁻¹).val.map fst := rfl
  have a : T X = T Y := Units.ext h.a
  have b : T Z = T Y := Units.ext h.b
  have e (M : (Matrix I I (Dual E))ˣ) :
      (M⁻¹).val.map snd = -((T M)⁻¹).val * (M.val.map snd * ((T M)⁻¹).val) := by
    have k := change_mul M.val (M⁻¹).val
    have h1 : (1 : Matrix I I (Dual E)).map snd = 0 := by
      ext i j
      simp only [Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]
      split <;> rfl
    rw [M.mul_inv, ← m, ← n, h1] at k
    have t := congrArg (fun A => ((T M)⁻¹).val * A) k
    rw [Matrix.mul_zero, Matrix.mul_add, ← Matrix.mul_assoc, (T M).inv_mul, Matrix.one_mul] at t
    rw [Matrix.neg_mul]
    exact eq_neg_of_add_eq_zero_left t.symm
  refine ⟨by rw [← n,← n,a],by rw [← n,← n,b],?_⟩
  rw [e,e,e,a,b,h.d,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_add,Matrix.mul_smul]

end Trend

theorem trend_z {i : Vertex} (x y z : Patch i (Dual E))
    (h : Trend c x.Y y.Y z.Y) :
    Trend c x.coordinates.Z y.coordinates.Z z.coordinates.Z := by
  have hd : Trend c x.pivot.unit.val y.pivot.unit.val z.pivot.unit.val :=
    h.reindex Sum.inl Sum.inl
  exact (h.reindex Sum.inr Sum.inr).sub
    (((h.reindex Sum.inr Sum.inl).mul hd.inverse).mul (h.reindex Sum.inl Sum.inr))

end Branch

namespace PacketChart
open Branch TrivSqZeroExt

variable {K E ι : Type} [Field K] [Field E] [Algebra K E] {n : ℕ}
    {r : VectorZ ι n} (g : PacketChart K r)
    {u : Pairs g.diagram E} {p q a : Pairs g.diagram (Dual E)}

theorem project_recovers (p : Pairs g.diagram (Dual E)) (l : Bool) (v) :
    ((g.gauge v).toChart (Dual E) * g.projectAt p l v *
      (g.gauge v).ofChart (Dual E)).toBlocks₂₁ = g.point p l v := by
  rw [projectAt, splitProj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Gauge.to_of,Matrix.one_mul,
    Matrix.mul_assoc, Gauge.to_of, Matrix.mul_one, graphColumns,
    Matrix.fromRows_mul, Matrix.mul_fromCols (g.point p l v), Matrix.mul_one]
  rfl

theorem trend_point (hp : p.map (base K E).toRingHom = u)
    (hq : q.map (base K E).toRingHom = u) (ha : a.map (base K E).toRingHom = u)
    (c : E) (l : Bool) (h : g.moves p l = g.moves q l + c • g.moves a l) (v) :
    Trend c (g.point p l v) (g.point q l v) (g.point a l v) := by
  have t : Trend c (g.projectAt p l v) (g.projectAt q l v) (g.projectAt a l v) :=
    ⟨(g.project_base hp _ _).trans (g.project_base hq _ _).symm,
      (g.project_base ha _ _).trans (g.project_base hq _ _).symm, congrFun h v⟩
  have f : ((g.gauge v).toChart (Dual E)).map snd = 0 := rfl
  have b : ((g.gauge v).ofChart (Dual E)).map snd = 0 := rfl
  rw [← g.project_recovers, ← g.project_recovers q, ← g.project_recovers a]
  exact (((Trend.constant _ f).mul t).mul (Trend.constant _ b)).reindex Sum.inr Sum.inl

theorem trend_plane (hp : p.map (base K E).toRingHom = u)
    (hq : q.map (base K E).toRingHom = u) (ha : a.map (base K E).toRingHom = u)
    (c : E) (h : ∀ l, g.moves p l = g.moves q l + c • g.moves a l) :
    snd ∘ p.normal.zEntry = snd ∘ q.normal.zEntry + c • (snd ∘ a.normal.zEntry) := by
  have y (v) : Trend c (p.graph v).Y (q.graph v).Y (a.graph v).Y := by
    have b := (g.trend_point hp hq ha c false (h false) v).sub
      (g.trend_point hp hq ha c true (h true) v)
    simp only [point, Bool.false_eq_true, ite_false, ite_true, add_sub_cancel_left] at b
    exact b
  funext i
  exact congrFun (congrFun (trend_z _ _ _ (y i.1)).d i.2.1) i.2.2

end PacketChart

end ThreePlane.Exchange
