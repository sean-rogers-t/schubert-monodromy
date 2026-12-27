module

public import ThreeGlobal.ExchangeThreeMarkArc

/-!
# Simultaneous control of all marked points in a common chart

An ambient representation has algebraically independent entries. A fixed
quotient is rational in them. If the Hom space from one given mark into
that quotient vanishes, the projection kills every mark of that size.
The assertion applies to arbitrary marks, including special ones.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Triple

open Matrix ThreePlane.Pair ThreePlane.Profile Obstruction Block Branch

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {d a b : ArmVertex ι n → ℕ}

open Polynomial

variable {s : VectorZ ι n} (g : Block.Chart K d s)
    {M : Family d L} {N : Family b L} {P : VertexMaps d b L}

theorem transfer [Infinite L] (h : AlgebraicIndependent K (values M))
    (l : Lift K M N P) (hp : Intertwines M N P)
    (x y : g.Slot → L) (hx : g.outer x = M) (hy : g.outer y = M)
    (zero : ∀ B, Intertwines (g.family x true) N B → B = 0) (v) :
    P v * g.incl y v = 0 := by
  let z := fun j => C (x j) + X * C (y j - x j)
  have end0 : evalRingHom 0 ∘ z = x := by ext; simp [z]
  have end1 : evalRingHom 1 ∘ z = y := by ext; simp [z]
  let f := MvPolynomial.aeval (R := K) (values (g.outer z))
  let q := MvPolynomial.aeval (values M) l.q
  let J : VertexMaps d b L[X] := fun v => (l.J v).map f
  let U : Family (g.size true) L[X] := fun e => f l.q • arcInner g z e
  let V : Family b L[X] := fun e => (l.B e).map f
  let Z : VertexMaps (g.size true) b L[X] := fun v => J v * arcIncl g z v
  have h0 : evalRingHom 0 ∘ f = ⇑(MvPolynomial.aeval (R := K) (values M)) :=
    funext (substitute_eval g z 0 x M end0 hx)
  have h1 : evalRingHom 1 ∘ f = ⇑(MvPolynomial.aeval (R := K) (values M)) :=
    funext (substitute_eval g z 1 y M end1 hy)
  have hU (e) : (U e).map (evalRingHom 0) = q • g.family x true e := by
    dsimp only [U]
    rw [map_scale,inner_eval,end0]
    exact congrArg (fun c => c • g.family x true e) (congrFun h0 l.q)
  have hV (e) : (V e).map (evalRingHom 0) = q • N e := by
    dsimp only [V]
    rw [Matrix.map_map,h0,l.quotient]
  have vanish : Z = 0 := by
    apply rigid_line U V Z
    · intro T ht
      apply zero T
      intro e
      have same := ht e
      dsimp only at same
      rw [hU,hV,Matrix.mul_smul,Matrix.smul_mul] at same
      rw [← sub_eq_zero,← smul_sub] at same
      exact sub_eq_zero.mp ((smul_eq_zero.mp same).resolve_left l.hq)
    intro e
    have eq : J (armTarget e) * (f l.q • g.outer z e) =
        V e * J (armSource e) := l.intertwine h hp (g.outer z) e
    dsimp only [Z,U]
    rw [Matrix.mul_assoc,Matrix.mul_smul,← incl_move_arc,← Matrix.smul_mul,
      ← Matrix.mul_assoc,eq,Matrix.mul_assoc]
  have eq : (Z v).map (evalRingHom 1) = 0 := by
    rw [vanish,Pi.zero_apply,Matrix.map_zero _ (map_zero _)]
  dsimp only [Z,J] at eq
  rw [Matrix.map_mul,Matrix.map_map,h1,l.project,incl_eval,end1,Matrix.smul_mul] at eq
  exact (smul_eq_zero.mp eq).resolve_left l.hr

end ThreePlane.Exchange.Triple
