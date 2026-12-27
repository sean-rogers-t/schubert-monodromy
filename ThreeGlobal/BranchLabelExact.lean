module

public import ThreeGlobal.RankObstructionSplit
public import ThreeGlobal.RankObstructionTransfer

/-!
# Perpendicularity and short exact sequences of families
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

namespace Obstruction

open Block

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {a b c z : ArmVertex ι n → ℕ}
  {M : Family b L} {N : Family z L}


theorem Decomposition.projection (d : Decomposition M a c) :
    Intertwines M d.quot d.q := by
  intro e
  have t := congrArg (fun Z => d.q (armTarget e) * M e * Z) (d.total (armSource e))
  rw [Matrix.mul_add,← Matrix.mul_assoc,d.lower,Matrix.zero_mul,zero_add,Matrix.mul_one] at t
  rw [quot, Matrix.mul_assoc (d.q _ * M _)]
  exact t.symm

variable [Fintype ι]

theorem perp_of_no_maps (h : euler (asInt b) (asInt z) = 0)
    (e : ∀ X, Intertwines M N X → X = 0) : Perp M N := by
  rw [finrank_delta M N,sub_eq_zero, Nat.cast_inj] at h
  have hi : Function.Injective (delta M N) := LinearMap.ker_eq_bot.mp
    (LinearMap.ker_eq_bot'.mpr (fun X f => e X (delta_zero.mp f)))
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp hi⟩

theorem perp_of_onto (h : euler (asInt b) (asInt z) = 0)
    (e : Function.Surjective (delta M N)) : Perp M N := by
  rw [finrank_delta M N,sub_eq_zero, Nat.cast_inj] at h
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mpr e,e⟩

theorem Perp.joint [IsAlgClosed L] {P : Family b L} {Q : Family z L}
    (h : Perp M N) (x : AlgebraicIndependent K (Sum.elim (values M) (values N)))
    (y : AlgebraicIndependent K (Sum.elim (values P) (values Q))) : Perp P Q := by
  obtain ⟨σ,hs⟩ := match_parameters x y
  have e : twist σ M = P := funext fun t => Matrix.ext fun i j => hs (.inl ⟨t,i,j⟩)
  have f : twist σ N = Q := funext fun t => Matrix.ext fun i j => hs (.inr ⟨t,i,j⟩)
  apply perp_of_no_maps h.euler_eq
  intro X t
  by_contra ne
  have a := t.twisted σ.symm
  rw [← e,← f,untwist,untwist] at a
  exact twistMap_ne σ.symm ne ((perp_iff.mp h).1 _ a)

theorem Perp.on_left (h : Perp M N) (d : Decomposition M a c)
    (ha : euler (asInt a) (asInt z) = 0)
    (hc : euler (asInt c) (asInt z) = 0) :
    Perp d.sub N ∧ Perp d.quot N := by
  constructor
  · apply perp_of_onto ha
    intro A
    obtain ⟨X,hX⟩ := h.2 (fun e => A e * d.p (armSource e))
    refine ⟨fun v => X v * d.i v,?_⟩
    funext e
    have t : X (armTarget e) * M e - N e * X (armSource e) =
        A e * d.p (armSource e) := congrFun hX e
    rw [delta_apply,Matrix.mul_assoc,d.inc e,← Matrix.mul_assoc,← Matrix.mul_assoc,
      ← Matrix.sub_mul,t,Matrix.mul_assoc,d.first,Matrix.mul_one]
  apply perp_of_no_maps hc
  intro X t
  funext v
  have w : X v * d.q v = 0 := congrFun ((perp_iff.mp h).1 _ (t.comp d.projection)) v
  simpa only [Matrix.mul_assoc,d.second,Matrix.mul_one,Matrix.zero_mul,Pi.zero_apply] using
    congrArg (fun Y => Y * d.j v) w

theorem Perp.on_right (h : Perp N M) (d : Decomposition M a c)
    (ha : euler (asInt z) (asInt a) = 0)
    (hc : euler (asInt z) (asInt c) = 0) :
    Perp N d.sub ∧ Perp N d.quot := by
  constructor
  · apply perp_of_no_maps ha
    intro X t
    funext v
    have w : d.i v * X v = 0 := congrFun ((perp_iff.mp h).1 _ (d.inc.comp t)) v
    simpa only [← Matrix.mul_assoc,d.first,Matrix.one_mul,Matrix.mul_zero,Pi.zero_apply] using
      congrArg (fun Y => d.p v * Y) w
  apply perp_of_onto hc
  intro A
  obtain ⟨X,hX⟩ := h.2 (fun e => d.j (armTarget e) * A e)
  refine ⟨fun v => d.q v * X v,?_⟩
  funext e
  have t : X (armTarget e) * N e - M e * X (armSource e) =
      d.j (armTarget e) * A e := congrFun hX e
  rw [delta_apply,← Matrix.mul_assoc (d.quot e),← d.projection e,Matrix.mul_assoc,
    Matrix.mul_assoc,← Matrix.mul_sub,t,← Matrix.mul_assoc,d.second,Matrix.one_mul]

theorem Decomposition.left (d : Decomposition M a c)
    (h : euler (asInt b) (asInt z) = 0)
    (p : Perp d.sub N) (q : Perp d.quot N) : Perp M N := by
  apply perp_of_no_maps h
  intro X t
  have e (v) : X v * d.i v = 0 := congrFun ((perp_iff.mp p).1 _ (t.comp d.inc)) v
  have a (v) : X v * d.j v * d.q v = X v := by
    have eq := congrArg (fun u => X v * u) (d.total v)
    rw [Matrix.mul_add,← Matrix.mul_assoc,e,Matrix.zero_mul,zero_add,Matrix.mul_one,
      ← Matrix.mul_assoc] at eq
    exact eq
  have i : Intertwines d.quot N (fun v => X v * d.j v) := by
    intro b
    rw [quot,← Matrix.mul_assoc,← Matrix.mul_assoc,a,t b,Matrix.mul_assoc]
  funext v
  have z : X v * d.j v = 0 := congrFun ((perp_iff.mp q).1 _ i) v
  rw [← a v,z,Matrix.zero_mul,Pi.zero_apply]

theorem Decomposition.right (d : Decomposition M a c)
    (h : euler (asInt z) (asInt b) = 0)
    (p : Perp N d.sub) (q : Perp N d.quot) : Perp N M := by
  apply perp_of_no_maps h
  intro X t
  have e (v) : d.q v * X v = 0 := congrFun ((perp_iff.mp q).1 _ (d.projection.comp t)) v
  have a (v) : d.i v * (d.p v * X v) = X v := by
    have eq := congrArg (fun u => u * X v) (d.total v)
    rw [Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc,e,Matrix.mul_zero,add_zero,
      Matrix.one_mul] at eq
    exact eq
  have i : Intertwines N d.sub (fun v => d.p v * X v) := by
    intro b
    rw [sub,Matrix.mul_assoc (d.p _ * M _),a,Matrix.mul_assoc,t b,Matrix.mul_assoc]
  funext v
  have w : d.p v * X v = 0 := congrFun ((perp_iff.mp p).1 _ i) v
  rw [← a v,w,Matrix.mul_zero,Pi.zero_apply]

end Obstruction

end ThreePlane.Exchange
