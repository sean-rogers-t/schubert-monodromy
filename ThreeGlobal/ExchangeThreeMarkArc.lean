module

public import ThreeGlobal.ExchangeThreeMarkLift

/-!
# Polynomial arc in a common marked chart

The graph and the free arrow entries all vary on one line. The ambient
representation need agree at the endpoints only.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Triple

open Matrix ThreePlane.Pair ThreePlane.Profile Obstruction Block Branch

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {d a b : ArmVertex ι n → ℕ}

open Polynomial PacketChart ThreePlane.Affine

variable {s : VectorZ ι n} (g : Block.Chart K d s)

def evaluation (K : Type) [Field K] [Algebra K L] (t : L) : L[X] →ₐ[K] L :=
  (aeval (R := L) t).restrictScalars K

theorem ev_eq (K : Type) [Field K] [Algebra K L] (t : L) :
    ⇑(evalRingHom t) = ⇑(evaluation K t) := rfl

def arcInner (z : g.Slot → L[X]) : Family (g.size true) L[X] :=
  fun e => Matrix.of fun i j => z (g.pick true ⟨e,i,j⟩)

def arcIncl (z : g.Slot → L[X]) : VertexMaps (g.size true) d L[X] :=
  fun v => ((g.gauge v).ofChart L[X] * graphColumns (g.gr z v)).submatrix id (g.left v)

variable (z : g.Slot → L[X])

omit [Algebra K L] in
theorem inner_eval (t : L) (e) :
    (arcInner g z e).map (evalRingHom t) = g.family (evalRingHom t ∘ z) true e := rfl

theorem incl_eval (t : L) (v) :
    (arcIncl g z v).map (evalRingHom t) = g.incl (evalRingHom t ∘ z) v := by
  rw [ev_eq K,arcIncl,← submatrix_map,Matrix.map_mul,Gauge.ofChart_map,graphColumns,
    fromRows_map,Matrix.map_one _ (map_zero _) (map_one _)]
  rfl

theorem outer_eval (t : L) (e) :
    (g.outer z e).map (evalRingHom t) = g.outer (evalRingHom t ∘ z) e := by
  rw [ev_eq K,Block.Chart.outer,← Gauge.unarrow_map,Block.Chart.outer]
  simp only [PacketChart.assemble,fromBlocks_map,Matrix.map_sub _ (map_sub _),
    Matrix.map_add _ (map_add _),Matrix.map_mul]
  rfl

theorem incl_move_arc [Infinite L] (e) :
    g.outer z e * arcIncl g z (armSource e) =
      arcIncl g z (armTarget e) * arcInner g z e := by
  apply Matrix.ext
  intro i j
  refine Polynomial.funext fun t => ?_
  change (Matrix.map _ (evalRingHom t)) i j = (Matrix.map _ (evalRingHom t)) i j
  rw [Matrix.map_mul,Matrix.map_mul,outer_eval,incl_eval,incl_eval,inner_eval,g.incl_move]

theorem substitute_eval (t : L) (x : g.Slot → L) (M : Family d L)
    (ht : evalRingHom t ∘ z = x) (hx : g.outer x = M)
    (p : MvPolynomial (Block.Index d) K) :
    evalRingHom t (MvPolynomial.aeval (values (g.outer z)) p) = MvPolynomial.aeval (values M) p := by
  rw [ev_eq K,MvPolynomial.comp_aeval_apply]
  congr 2
  funext ⟨e,i,j⟩
  rw [← ev_eq K]
  exact congrArg (fun A => A i j) ((outer_eval g z t e).trans
    (by rw [ht,hx]))

end ThreePlane.Exchange.Triple
