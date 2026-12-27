module

public import ThreeGlobal.ExchangeThreeMarkLine

/-!
# Clearing rational quotient coordinates

The quotient and its projection may have different common denominators.
Only the former is needed in the polynomial intertwining equation.
The latter is needed at the two endpoints of a comparison.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Triple

open Matrix ThreePlane.Pair ThreePlane.Profile Obstruction Block Branch

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {d a b : ArmVertex ι n → ℕ}

open MvPolynomial

private theorem clear_entries {I J : Type} [Fintype J]
    {x : I → L} (h : AlgebraicIndependent K x) (z : J → L) (hz : ∀ j, z j ∈ coordField K x) :
    ∃ (c : MvPolynomial I K) (p : J → MvPolynomial I K),
      aeval x c ≠ 0 ∧ ∀ j, aeval x (p j) = aeval x c * z j := by
  classical
  choose a b good eq _ using (fun j => Residual.invariant_fraction h (hz j))
  refine ⟨∏ j, b j,fun j => a j * ∏ i ∈ Finset.univ.erase j, b i,?_,?_⟩
  · rw [Ne,map_eq_zero_iff _ h]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => good j
  intro j
  rw [map_mul,← eq j,← Finset.mul_prod_erase _ b (Finset.mem_univ j),map_mul]
  ring

structure Lift (K : Type) [Field K] [Algebra K L]
    (M : Family d L) (N : Family b L) (P : VertexMaps d b L) where
  q : MvPolynomial (Block.Index d) K
  r : MvPolynomial (Block.Index d) K
  B : Family b (MvPolynomial (Block.Index d) K)
  J : VertexMaps d b (MvPolynomial (Block.Index d) K)
  hq : aeval (values M) q ≠ 0
  hr : aeval (values M) r ≠ 0
  quotient (e) : (B e).map (aeval (values M)) = aeval (values M) q • N e
  project (v) : (J v).map (aeval (values M)) = aeval (values M) r • P v

variable {M : Family d L} {N : Family b L} {P : VertexMaps d b L}

theorem make_lift [Fintype ι] (h : AlgebraicIndependent K (values M))
    (hp : ∀ v i j, P v i j ∈ coordField K (values M))
    (hn : ∀ e i j, N e i j ∈ coordField K (values M)) : Nonempty (Lift K M N P) := by
  let F : (Σ v, Fin (b v) × Fin (d v)) → L := fun ⟨v,i,j⟩ => P v i j
  obtain ⟨r,J,hr,hJ⟩ := clear_entries h F (fun ⟨v,i,j⟩ => hp v i j)
  obtain ⟨q,B,hq,hB⟩ := clear_entries h (values N) (fun ⟨e,i,j⟩ => hn e i j)
  exact ⟨⟨q,r,fun e => Matrix.of fun i j => B ⟨e,i,j⟩,fun v => Matrix.of fun i j => J ⟨v,i,j⟩,
    hq,hr,fun e => Matrix.ext fun i j => hB ⟨e,i,j⟩,fun v => Matrix.ext fun i j => hJ ⟨v,i,j⟩⟩⟩

theorem map_scale {i j R S : Type} [CommRing R] [CommRing S] {F : Type}
    [FunLike F R S] [RingHomClass F R S] {f : F} (c : R) (A : Matrix i j R) :
    (c • A).map f = f c • A.map f := by
  ext
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,map_mul]

theorem Lift.intertwine (l : Lift K M N P) (h : AlgebraicIndependent K (values M))
    (hp : Intertwines M N P) {R : Type} [CommRing R] [Algebra K R] (G : Family d R)
    (e : ArmArrow ι n) :
    (l.J (armTarget e)).map (aeval (values G)) * (aeval (values G) l.q • G e) =
      (l.B e).map (aeval (values G)) * (l.J (armSource e)).map (aeval (values G)) := by
  let W : Family d (MvPolynomial (Block.Index d) K) := fun e => Matrix.of fun i j => X ⟨e,i,j⟩
  have ke {S : Type} [CommRing S] [Algebra K S] (T : Family d S) :
      (W e).map (aeval (values T)) = T e := Matrix.ext fun i j => aeval_X (values T) ⟨e,i,j⟩
  have eq : l.J (armTarget e) * (l.q • W e) = l.B e * l.J (armSource e) := by
    apply Matrix.map_injective (f := aeval (values M)) h
    dsimp only
    rw [Matrix.map_mul,Matrix.map_mul,map_scale,ke,l.project,l.quotient,l.project,
      Matrix.mul_smul,Matrix.smul_mul,hp e,Matrix.smul_mul,Matrix.mul_smul]
  have eq' := congrArg (fun A => Matrix.map A (aeval (values G))) eq
  simpa only [Matrix.map_mul,map_scale,ke] using eq'

end ThreePlane.Exchange.Triple
