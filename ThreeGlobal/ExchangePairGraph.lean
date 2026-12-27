module

public import ThreeGlobal.ExchangePairKernel
public import ThreeGlobal.ExchangeOrbitChart
public import ThreeGlobal.ProfileMixed
public import ThreeGlobal.PairBlocksGaugeLift

/-!
# Comparing graph coordinates over the same generic pair

A graph chart containing a special fiber lifts over its local ring.
At an independent system of arrows the graph coordinates of each
balanced packet are algebraic, so specialization preserves the
polynomial kernel of the joint coordinate tuple.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix MvPolynomial ThreePlane.Pair ThreePlane.Profile

variable {K L F R ι : Type} [Field K] [Field L] [Field F] [CommRing R]
  [Algebra K L] [Algebra K R] [Algebra K F] {n : ℕ} {r : VectorZ ι n}

namespace PacketChart

abbrev Family (r : VectorZ ι n) (R : Type) [CommRing R] :=
  ChainPair (fun i j => (r (some (i, j))).toNat) (r none).toNat R

private theorem family_rank (r : VectorZ ι n) (v : ArmVertex ι n) :
    armRank (fun i j => (r (some (i, j))).toNat) (r none).toNat v = (r v).toNat := by
  rcases v with _ | ⟨i,j⟩ <;> rfl

variable (g p : PacketChart K r)

abbrev GraphSlot := Σ v : ArmVertex ι n, g.Cod v × g.Dom v

def graphValues (U : g.Graphs R) (t : g.GraphSlot) : R := U t.1 t.2.1 t.2.2

def pairValues (ar : ι → Arrows n R) (U : g.Graphs R) (V : p.Graphs R) :
    Entry ι n ⊕ g.GraphSlot ⊕ p.GraphSlot → R :=
  Sum.elim (entries ar) (Sum.elim (g.graphValues U) (p.graphValues V))

theorem entries_family (z : Family r R) (f : R →ₐ[K] L) :
    entries (z.map f.toRingHom).ar = f ∘ entries z.ar := entries_map z.ar f.toRingHom

private theorem pairValues_map (z : Family r R) (U : g.Graphs R) (V : p.Graphs R)
    (f : R →ₐ[K] L) :
    g.pairValues p (z.map f.toRingHom).ar (fun v => (U v).map f) (fun v => (V v).map f) =
      f ∘ g.pairValues p z.ar U V := by
  funext t
  rcases t with t | t | t
  · exact congrFun (entries_family z f) t
  · rfl
  · rfl

theorem packet_injective (L : Type) [Field L] [Algebra K L] :
    Function.Injective (g.packet (L := L)) := by
  intro U V e
  exact funext fun v => (g.gauge v).plane_injective L (congrFun e v)

private theorem lift_graphs (f : R →ₐ[K] L) [IsLocalHom f] (j : R →ₐ[K] F)
    (P : ∀ v : ArmVertex ι n, Submodule R (Fin (armDim v) → R))
    (hp : ∀ v, Good (armRank (fun i a => (r (some (i, a))).toNat) (r none).toNat v) (P v))
    (A : g.Graphs L) (ha : ∀ v, extend f.toRingHom (P v) = g.packet A v) :
    ∃ U : g.Graphs R, (fun v => (U v).map f) = A ∧
      g.packet (fun v => (U v).map j) = fun v => extend j.toRingHom (P v) := by
  simp only [family_rank] at hp
  choose U hU hA using fun v => (g.gauge v).exists_lift_plane f (P v) (hp v) (A v) (ha v)
  refine ⟨U, funext hA, ?_⟩
  funext v
  exact ((g.gauge v).plane_map (U v) j).trans (congrArg (extend j.toRingHom) (hU v))

variable [Fintype ι]

private theorem graph_algebraic {ar : ι → Arrows n F} (hi : AlgebraicIndependent K (entries ar))
    (hr : 0 ≤ r) (he : euler r (dims ι n - r) = 0)
    {U : g.Graphs F} (hu : preserved ar (g.packet U)) (t : g.GraphSlot) :
    IsAlgebraic (Algebra.adjoin K (Set.range (entries ar))) (g.graphValues U t) :=
  (g.generic_parameters hi hr he hu).2 (.inl t)

/-- Compare the tuple of two graphs and the arrow entries over a local ring,
its residue field, and a field containing the local ring. -/
theorem pair_kernel_local (z : Family r R) (f : R →ₐ[K] L) [IsLocalHom f]
    (j : R →ₐ[K] F) (hj : Function.Injective j)
    (A : g.Graphs L) (B : p.Graphs L)
    (ha : (z.map f.toRingHom).leftAt = g.packet A)
    (hb : (z.map f.toRingHom).rightAt = p.packet B)
    (hi : AlgebraicIndependent K (entries (z.map f.toRingHom).ar))
    (hr : 0 ≤ r) (he : euler r (dims ι n - r) = 0) :
    ∃ (U : g.Graphs F) (V : p.Graphs F), g.packet U = (z.map j.toRingHom).leftAt ∧
      p.packet V = (z.map j.toRingHom).rightAt ∧
      (aeval (R := K) (g.pairValues p (z.map f.toRingHom).ar A B)).ker =
      (aeval (R := K) (g.pairValues p (z.map j.toRingHom).ar U V)).ker := by
  obtain ⟨U, hU, eU⟩ := g.lift_graphs f j z.leftAt z.good_leftAt A
    (fun v => (z.leftAt_map f.toRingHom v).symm.trans (congrFun ha v))
  obtain ⟨V, hV, eV⟩ := p.lift_graphs f j z.rightAt z.good_rightAt B
    (fun v => (z.rightAt_map f.toRingHom v).symm.trans (congrFun hb v))
  have hu := eU.trans (funext fun v => (z.leftAt_map j.toRingHom v).symm)
  have hv := eV.trans (funext fun v => (z.rightAt_map j.toRingHom v).symm)
  refine ⟨_, _, hu, hv, ?_⟩
  rw [← hU, ← hV, g.pairValues_map, g.pairValues_map]
  rw [entries_family] at hi
  have hi' : AlgebraicIndependent K (entries (z.map j.toRingHom).ar) := by
    rw [entries_family]
    exact (AlgebraicIndependent.of_comp f hi).map (f := j) hj.injOn
  have hl := left_preserved (z.map j.toRingHom)
  have hq := right_preserved (z.map j.toRingHom)
  rw [← hu] at hl
  rw [← hv] at hq
  apply specialized_kernel _ _ f j hj hi
  rw [← entries_family z j]
  rintro (t | t)
  · exact g.graph_algebraic hi' hr he hl t
  · exact p.graph_algebraic hi' hr he hq t

end PacketChart

end ThreePlane.Exchange
