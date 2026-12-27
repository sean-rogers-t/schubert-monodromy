module

public import ThreeGlobal.Conclusion
public import ThreeGlobal.Fixed
public import ThreeGlobal.ScaledInfinity
public import ThreeGlobal.Parity
public import ThreeGlobal.PairRigidity
public import ThreeGlobal.ProfileFew
public import ThreeGlobal.ProfileIgnore
public import ThreeGlobal.BlockChain
public import ThreeGlobal.TableAction
public import ThreeGlobal.TileExample
public import ThreeGlobal.ExchangeConverse
public import ThreeGlobal.ExchangeHomSplit
public import ThreeGlobal.ExchangeCount
public import ThreeGlobal.ExchangeObstruction
public import ThreeGlobal.ExchangeExample
public import ThreeGlobal.BranchArrowInvolution
public import ThreeGlobal.ExchangeMiddle
public import ThreeGlobal.BranchConsequences
public import ThreeGlobal.ExchangeWreathColorStep
public import ThreeGlobal.RankObstructionLine
public import ThreeGlobal.RealizeComposition
public import ThreeGlobal.RealizeInduction
public import ThreeGlobal.RealizeObserver
public import ThreeGlobal.RealizeReduction
public import ThreeGlobal.BranchLabelRationalField
public import ThreeGlobal.BranchLabelRationalLinear
public import ThreeGlobal.BranchExposed
public import ThreeGlobal.RankObstructionNewMutual
public import ThreeGlobal.RealizeIndependent
public import ThreeGlobal.ExchangeRankInduction
public import ThreeGlobal.UniformRealization
public import ThreeGlobal.BranchIncidence
public import ThreeGlobal.ExchangeOrientationChart
public import ThreeGlobal.BranchGradient
public import ThreeGlobal.ExchangeOrientationWindow
public import ThreeGlobal.ExchangeCovariance
public import ThreeGlobal.ExchangeObserveRank
public import ThreeGlobal.ExchangeExterior
public import ThreeGlobal.ExchangeRankConstruction
public import ThreeGlobal.ExchangeNumberFlags
public import ThreeGlobal.ExchangeRecover
public import ThreeGlobal.ExchangeOrderMoveStrict
public import ThreeGlobal.ExchangeGridFlags
public import ThreeGlobal.ExchangeCanonicalFlags
public import ThreeGlobal.ExchangeGenericArithmetic
public import ThreeGlobal.ExchangeUnordered
public import ThreeGlobal.ExchangeUnorderedBudget
public import ThreeGlobal.ExchangeIntervalFlags

/-!
# Full classification of Schubert monodromy

Scaling at infinity supplies the field input. Duality on the generic
flag chart transfers the theorem from dimension to codimension. In any
rank, the ordered-pair argument gives the converse to the divisorial
loss criterion and suffices to deduce symmetry from double transitivity.
The canonical reduction and the exchange argument classify the primitive
permutation actions by two numerical parameters. Vertical ramification
proves the recursive description in all ranks and reduces independence
to the chain test on the invariant partitions. Every independent tower
is realized by one shape over all algebraically closed fields of
characteristic zero. The rank construction proves full independence in every rank.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Place

open Module ThreePlane.Affine ThreePlane.Frame

open ThreePlane.Bridge ThreePlane.Cover ThreePlane.Trait
open AlgebraicGeometry CategoryTheory


theorem symmetric_of_fixed_field {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ}
    (shape : Shape a n m) (hk : k ≤ 3)
    (positive : ∃ P, Solution (geometricCell K ι n) a m P)
    (base : ∀ z : Generic K ι n, (∀ σ ∈ Inertia K ι n, σ z = z) →
      ∃ c : CellField K ι n, algebraMap (CellField K ι n) (Generic K ι n) c = z) :
    Function.Surjective (geometricAction K n m a) ∧
      Function.Surjective (incidenceAction K n m a) :=
  symmetric_of_density shape hk positive
    (fixed_dense (CellRing K ι n) (CellField K ι n) (Generic K ι n) base)

/-- Only the estimate at infinity is an additional hypothesis here.
Both actions are those of the original Schubert incidence problem. -/
theorem symmetric_of_infinity {K ι : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ}
    (shape : Shape a n m) (hk : k ≤ 3)
    (positive : ∃ P, Solution (geometricCell K ι n) a m P)
    (test : InfinityTest K ↥(strictIndices ι n) (Generic K ι n)) :
    Function.Surjective (geometricAction K n m a) ∧
      Function.Surjective (incidenceAction K n m a) := by
  classical
  exact symmetric_of_fixed_field shape hk positive
    (fixed_of_infinity K ↥(strictIndices ι n) (CellField K ι n) (Generic K ι n) test)

/-- For any positive Schubert problem with k at most three over algebraically
closed constants of characteristic zero, every permutation of the generic
solution planes occurs, as does every permutation of the generic incidence
lifts. No assumption on divisorial inertia or double transitivity is needed. -/
theorem schubert_symmetric {K ι : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ}
    (shape : Shape a n m) (hk : k ≤ 3)
    (positive : ∃ P, Solution (geometricCell K ι n) a m P) :
    Function.Surjective (geometricAction K n m a) ∧
      Function.Surjective (incidenceAction K n m a) :=
  symmetric_of_density shape hk positive (flag_inertia_dense K ι n)

open CategoryTheory.Limits MvPolynomial

/-- Density forces an actual divisorial collision as soon as there are
two distinct generic planes. Conversely nontrivial inertia needs at least
two planes. No rank bound is involved. The point may require extending K. -/
theorem nonreduced_divisor_iff_all {K ι : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ}
    (shape : Shape a n m)
    (positive : ∃ P, Solution (geometricCell K ι n) a m P) :
    (∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : Algebra K L)
      (x : ↥(strictIndices ι n) → L), (aeval (R := K) x).ker.height = 1 ∧
      ¬ AlgebraicGeometry.IsReduced (pullback (schubertMap K n m a)
        (Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom)))) ↔
      1 < Nat.card ↥(solutions (geometricCell K ι n) a m) := by
  have := (geometric_cell_finite K shape).1
  constructor
  · rintro ⟨_, _, _, _, _, hx, h⟩
    obtain ⟨σ,_,ne⟩ := (nonreduced_iff_inertia shape positive hx).mp h
    apply Finite.one_lt_card_iff_nontrivial.mpr
    by_contra! singleton
    exact ne (Equiv.Perm.ext fun _ => Subsingleton.elim _ _)
  intro hd
  have := Finite.one_lt_card_iff_nontrivial.mp hd
  obtain ⟨P, Q, ne⟩ := exists_pair_ne ↥(solutions (geometricCell K ι n) a m)
  obtain ⟨σ, hσ⟩ := global_transitive_all shape positive P Q
  obtain ⟨τ, hτ, he⟩ := interpolate (flag_inertia_dense K ι n) P σ
  by_contra no
  have sub : Subgroup.closure (Inertia K ι n) ≤ (geometricAction K n m a).ker := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    obtain ⟨L, _, _, _, x, hx, p, hp, hr⟩ := inertia_specialization_all shape positive g hg
    have red : AlgebraicGeometry.IsReduced (pullback (schubertMap K n m a)
        (Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom))) := by
      by_contra h
      exact no ⟨L, inferInstance, inferInstance, inferInstance, x, hx, h⟩
    have size := le_of_not_gt (fun lt => (Duality.nonreduced_iff_drop_all shape positive hx).mpr lt red)
    exact Equiv.Perm.ext fun Z => (hp.bijective_of_nat_card_le size).1 (hr Z)
  have hid : geometricAction K n m a τ = 1 := sub hτ
  rw [hid, Equiv.Perm.one_apply, hσ] at he
  exact ne he

/-- Original small-dimension entry point. -/
theorem nonreduced_divisor_iff {K ι : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ}
    (shape : Shape a n m) (hk : k ≤ 3)
    (positive : ∃ P, Solution (geometricCell K ι n) a m P) :
    (∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : Algebra K L)
      (x : ↥(strictIndices ι n) → L), (aeval (R := K) x).ker.height = 1 ∧
      ¬ AlgebraicGeometry.IsReduced (pullback (schubertMap K n m a)
        (Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom)))) ↔
      1 < Nat.card ↥(solutions (geometricCell K ι n) a m) :=
  have _ := hk
  nonreduced_divisor_iff_all shape positive

open ThreePlane.Duality

/-- A numerical sufficient criterion for full symmetry, with no rank bound.
It permits any number of branch divisors, but at most one lost point at each. -/
theorem symmetric_of_loss_bound {K ι : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ} (s : Shape a n m)
    (p : ∃ H, Solution (geometricCell K ι n) a m H)
    (bound : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L]
      (x : ↥(strictIndices ι n) → L), (aeval (R := K) x).ker.height = 1 →
      genericDegree K n m a ≤ Nat.card ↥(solutions (cellFrame (cellOver L x)) a m) + 1) :
    Function.Surjective (geometricAction K n m a) ∧
      Function.Surjective (incidenceAction K n m a) := by
  have := (geometric_cell_finite K s).1
  have all := generated (geometricAction K n m a) (Inertia K ι n) (by
    intro σ hσ
    obtain ⟨L,_,_,_,x,hx,q,hq,he⟩ := inertia_specialization_all s p σ hσ
    exact small_of_loss q hq (bound L x hx) _ he) (by
    intro P Q
    obtain ⟨σ,rfl⟩ := global_transitive_all s p P Q
    exact interpolate (flag_inertia_dense K ι n) P σ)
  let e := fieldLifts (generic_rows K n m a) s.size
  exact ⟨all, surjective_of_equivariant e.symm
    (equivariant_symm e (incidence_equivariant K a s.size)) all⟩

/-- Any exception to full symmetry forces at least two lost points over
a single flag divisor. The local length theorem upgrades this
to at least two distinct ramified points. -/
theorem exceptional_requires_loss {K ι : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ} (s : Shape a n m)
    (p : ∃ H, Solution (geometricCell K ι n) a m H)
    (bad : ¬ (Function.Surjective (geometricAction K n m a) ∧
      Function.Surjective (incidenceAction K n m a))) :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : Algebra K L)
      (x : ↥(strictIndices ι n) → L), (aeval (R := K) x).ker.height = 1 ∧
      Nat.card ↥(solutions (cellFrame (cellOver L x)) a m) + 1 < genericDegree K n m a ∧
      ¬ AlgebraicGeometry.IsReduced (specialFiber K m a x) := by
  by_contra no
  apply bad
  apply symmetric_of_loss_bound s p
  intro L _ _ _ x hx
  apply le_of_not_gt
  intro drop
  exact no ⟨L, inferInstance, inferInstance, inferInstance, x, hx, drop,
    (nonreduced_iff_drop_all s p hx).mpr (lt_trans (Nat.lt_succ_self _) drop)⟩

/-- All partitions in a rectangle with a side of length at most three.
The full symmetric group acts on the geometric generic solution planes
and, under the natural bijection, on the unmarked incidence lifts. -/
theorem schubert_symmetric_min {K ι : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ}
    (shape : Shape a n m) (small : min k (n - k) ≤ 3)
    (positive : ∃ P, Solution (geometricCell K ι n) a m P) :
    Function.Surjective (geometricAction K n m a) ∧
      Function.Surjective (incidenceAction K n m a) := by
  by_cases hk : k ≤ 3
  · exact schubert_symmetric shape hk positive
  have hm : m ≤ 3 := by
    have := shape.size
    omega
  have pos := (Duality.dual_positive K shape.size shape.rows shape.bound).mp positive
  have result := schubert_symmetric (Duality.transpose_shape shape) hm pos
  have transfer := Duality.duality_transfer K shape.size shape.rows shape.bound
  exact ⟨transfer.1.mpr result.1, transfer.2.mpr result.2⟩

section EveryRank

theorem twice_of_surjective {G Z : Type*} [Group G] {ρ : G →* Equiv.Perm Z}
    (surj : Function.Surjective ρ) : Twice ρ := by
  classical
  intro u v x y huv hxy
  let s := Equiv.swap u x
  have hs : s u = x := Equiv.swap_apply_left _ _
  have hv : x ≠ s v := hs ▸ s.injective.ne huv
  obtain ⟨σ,he⟩ := surj (Equiv.swap (s v) y * s)
  refine ⟨σ,?_,?_⟩
  · rw [he, Equiv.Perm.mul_apply, hs, Equiv.swap_apply_of_ne_of_ne hv hxy]
  · rw [he, Equiv.Perm.mul_apply, Equiv.swap_apply_left]

variable {K ι : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ} (s : Shape a n m)
    (p : ∃ H, Solution (geometricCell K ι n) a m H)

include s p

/-- In all Grassmannians transitivity on distinct ordered pairs suffices.
There is no additional transposition hypothesis. -/
theorem schubert_symmetric_of_twice (tr : Twice (geometricAction K n m a)) :
    Function.Surjective (geometricAction K n m a) ∧
      Function.Surjective (incidenceAction K n m a) :=
  symmetric_of_loss_bound s p fun _ _ _ _ _ ht => Pair.loss_bound_of_twice s p ht tr

/-- A group-theoretic test on the unmarked incidence cover itself. -/
theorem incidence_symmetric_iff_twice :
    Function.Surjective (incidenceAction K n m a) ↔ Twice (incidenceAction K n m a) :=
  ⟨twice_of_surjective, fun tr =>
    (schubert_symmetric_of_twice s p (Twice.transfer
      (fieldLifts (generic_rows K n m a) s.size) (incidence_equivariant K a s.size) tr)).2⟩

theorem symmetric_iff_twice :
    Function.Surjective (geometricAction K n m a) ↔ Twice (geometricAction K n m a) :=
  ⟨twice_of_surjective, fun tr => (schubert_symmetric_of_twice s p tr).1⟩

/-- A geometric test for full symmetry in every rank. Failure is equivalent
to simultaneous ramification at two distinct geometric points of one divisor. -/
theorem symmetric_iff_loss_bound :
    (Function.Surjective (geometricAction K n m a) ∧
      Function.Surjective (incidenceAction K n m a)) ↔
    ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L] (x : ↥(strictIndices ι n) → L),
      (aeval (R := K) x).ker.height = 1 →
      genericDegree K n m a ≤ Nat.card ↥(solutions (cellFrame (cellOver L x)) a m) + 1 :=
  ⟨fun h _ _ _ _ _ ht => Pair.loss_bound_of_twice s p ht (twice_of_surjective h.1),
    symmetric_of_loss_bound s p⟩

end EveryRank


section Classification

open ThreePlane.Profile

variable {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ} (s : Shape a n m)
    (p : ∃ H, Solution (geometricCell K ι n) a m H)

include s p

/-- The geometric dichotomy extends to the flag function field over any
characteristic-zero constant field. The profile orbits are unchanged by
passing to the algebraic closure of the constants. -/
theorem symmetric_of_twice_any_constants (t : Twice (geometricAction K n m a)) :
    Function.Surjective (geometricAction K n m a) ∧
      Function.Surjective (incidenceAction K n m a) := by
  obtain ⟨hp,ht,hs⟩ := arithmetic_transfer (K := K) s
  have g := hs (schubert_symmetric_of_twice s (hp.mp p) (ht t)).1
  let e := fieldLifts (generic_rows K n m a) s.size
  exact ⟨g,surjective_of_equivariant e.symm
    (equivariant_symm e (incidence_equivariant K a s.size)) g⟩

/-- Full symmetry, decided from the partition data by the integer
determinants in Profile.Pass. The set of centers includes the diagonal. -/
theorem classify_schubert :
    (Function.Surjective (geometricAction K n m a) ↔ (centers s).ncard ≤ 2) ∧
      (Function.Surjective (incidenceAction K n m a) ↔ (centers s).ncard ≤ 2) := by
  let e := fieldLifts (generic_rows K n m a) s.size
  have toRank : Function.Surjective (geometricAction K n m a) → (centers s).ncard ≤ 2 :=
    fun h => (twice_iff_rank K s p).mp (twice_of_surjective h)
  have both := fun h => symmetric_of_twice_any_constants s p ((twice_iff_rank K s p).mpr h)
  exact ⟨⟨toRank, fun h => (both h).1⟩, ⟨fun h =>
    toRank (surjective_of_equivariant (ρ := incidenceAction K n m a)
      (τ := geometricAction K n m a) e (incidence_equivariant K a s.size) h),
    fun h => (both h).2⟩⟩

/-- Second proof in small rank, this time through the Euler gap. -/
theorem schubert_symmetric_min_arithmetic (small : min k (n-k) ≤ 3) :
    Function.Surjective (geometricAction K n m a) ∧
      Function.Surjective (incidenceAction K n m a) := by
  have hi := rank_bound s
  have hn := s.size
  have h : (centers s).ncard ≤ 2 := by omega
  exact ⟨(classify_schubert s p).1.mpr h, (classify_schubert s p).2.mpr h⟩

/-- For at most three flags the sharper spacing forces full symmetry
through smaller side five. -/
theorem schubert_symmetric_three_flags (few : Fintype.card ι ≤ 3)
    (small : min k (n-k) ≤ 5) :
    Function.Surjective (geometricAction K n m a) ∧
      Function.Surjective (incidenceAction K n m a) := by
  have hi := rank_bound_three s few
  have hn := s.size
  have h : (centers s).ncard ≤ 2 := by omega
  exact ⟨(classify_schubert s p).1.mpr h, (classify_schubert s p).2.mpr h⟩


/-- Two arbitrary flags and any number of conditions contained in (2,1).
When the smaller side is at most four we can keep three arbitrary flags. -/
theorem schubert_symmetric_staircase (D : Finset ι)
    (small : ∀ i ∉ D, staircase 2 (a i))
    (few : D.card ≤ 2 ∨ D.card ≤ 3 ∧ min k m ≤ 4) :
    Function.Surjective (geometricAction K n m a) ∧
      Function.Surjective (incidenceAction K n m a) :=
  symmetric_of_twice_any_constants s p (twice_staircase K s D small few)

end Classification


section PrimitiveClassification

open ThreePlane.Profile ThreePlane.Exchange ThreePlane.Exchange.Letters

variable {K ι : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ} (s : Shape a n m)
    (hd : 1 < genericDegree K n m a) (hp : Blocks.Primitive K n m a)

include s hd hp

/-- For independent full flags on any ordinary Grassmannian, a primitive
action of degree greater than one is the full symmetric group acting on
subsets. This concerns both the subspaces and the actual incidence cover. -/
theorem schubert_primitive :
    SubsetModel (geometricAction K n m a) ∧ SubsetModel (incidenceAction K n m a) := by
  have hm : SubsetModel (geometricAction K n m a) := by
    by_cases h : Twice (geometricAction K n m a)
    · obtain ⟨⟨X⟩,fin⟩ := Nat.card_pos_iff.mp (show 0 < genericDegree K n m a by omega)
      have hn := Finite.one_lt_card_iff_nontrivial.mp hd
      exact model_of_symmetric (schubert_symmetric_of_twice s ⟨X.val,X.property⟩ h).1
    · exact model_of_not_twice s hp h
  have e : SameAction (incidenceAction K n m a) (geometricAction K n m a)
      (fieldLifts (generic_rows K n m a) s.size) :=
    SameAction.of_equivariant (incidence_equivariant K a s.size)
  exact ⟨hm,e.model hm⟩

/-- The number of ordered-pair orbits and the degree identify the model
uniquely. Both permutation actions are identified on one numbered alphabet. -/
theorem primitive_parameters :
    (∃! p : ℕ × ℕ, (centers s).ncard = p.1 + 1 ∧ genericDegree K n m a = p.2.choose p.1) ∧
    ∀ j N : ℕ, (centers s).ncard = j+1 → genericDegree K n m a = N.choose j →
      1 ≤ j ∧ 2*j ≤ N ∧ (1 < j → 2*j < N) ∧
      (∃ e, SameAction (geometricAction K n m a) (subsetAction (Fin N) j) e) ∧
      (∃ e, SameAction (incidenceAction K n m a) (subsetAction (Fin N) j) e) := by
  have h := (schubert_primitive s hd hp).1
  refine ⟨h.count_unique s, fun j N hr hn => ?_⟩
  obtain ⟨lo,hi,strict,e,he⟩ := h.recover s hr hn
  have p : SameAction (incidenceAction K n m a) (geometricAction K n m a)
      (fieldLifts (generic_rows K n m a) s.size) :=
    SameAction.of_equivariant (incidence_equivariant K a s.size)
  exact ⟨lo,hi,strict,⟨e,he⟩,⟨_,p.trans he⟩⟩

omit hp in
/-- Equivalence for an actual problem. This is not an existence assertion
for a prescribed subset action. -/
theorem schubert_primitive_iff :
    Blocks.Primitive K n m a ↔ SubsetModel (incidenceAction K n m a) := by
  refine ⟨fun h => (schubert_primitive s hd h).2, fun h => ?_⟩
  have p : SameAction (incidenceAction K n m a) (geometricAction K n m a)
      (fieldLifts (generic_rows K n m a) s.size) :=
    SameAction.of_equivariant (incidence_equivariant K a s.size)
  exact p.primitive h.primitive

end PrimitiveClassification

section RecursiveClassification

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange ThreePlane.Exchange.Wreath

variable {K ι : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ} (s : Shape a n m)

include s

/-- Any failure of the iterated description would already occur in a
balanced problem of no larger degree with a classified clique quotient.
For false this concerns full independence. For true it permits
synchronized letter permutations. -/
theorem schubert_obstruction (hd : 0 < genericDegree K n m a) (sync : Bool)
    (bad : ¬ (Iterated sync (geometricAction K n m a) ∧
      Iterated sync (incidenceAction K n m a))) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : IsAlgClosed L)
      (ar : ι → ThreePlane.Pair.Arrows n L), Nonempty (PacketBridge K s ar) ∧
      Obstruction K ar (genericDegree K n m a) sync := by
  obtain ⟨L,_,_,_,ar,hi,⟨u⟩⟩ := packet_bridge K s
  have q : Problem K ar (ranks (heights s) k) := ⟨hi,euler_shape s⟩
  have card : genericDegree K n m a = Nat.card (Fiber ar (ranks (heights s) k)) :=
    Nat.card_congr u.equiv
  refine ⟨L,inferInstance,inferInstance,inferInstance,ar,⟨u⟩,?_⟩
  rw [card]
  apply q.obstruction (card ▸ hd)
  intro h
  have g := h.transfer u.same.symm
  have p : SameAction (incidenceAction K n m a) (geometricAction K n m a)
      (fieldLifts (generic_rows K n m a) s.size) :=
    SameAction.of_equivariant (incidence_equivariant K a s.size)
  exact bad ⟨g,g.transfer p.symm⟩

open ThreePlane.Exchange.Letters ThreePlane.Duality

/-- The connected imprimitive case forces the middle layer. -/
theorem schubert_middle (h : Uncut s) (np : ¬ Blocks.Primitive K n m a) :
    ∃ j : ℕ, 2 ≤ j ∧ (centers s).ncard = j+1 ∧ genericDegree K n m a = (2*j).choose j ∧
      (∃ e, SameAction (geometricAction K n m a) (subsetAction (Fin (2*j)) j) e) ∧
      (∃ e, SameAction (incidenceAction K n m a) (subsetAction (Fin (2*j)) j) e) := by
  obtain ⟨j,lo,hr,hd,e,he⟩ := h.middle np
  have p : SameAction (incidenceAction K n m a) (geometricAction K n m a)
      (fieldLifts (generic_rows K n m a) s.size) :=
    SameAction.of_equivariant (incidence_equivariant K a s.size)
  exact ⟨j,lo,hr,hd,⟨e,he⟩,_,p.trans he⟩

/-- Connectivity of the nearest graph, detected by the triple test,
suffices for full classification even without primitivity. -/
theorem schubert_uncut (h : Uncut s) (hd : 1 < genericDegree K n m a) :
    Full (geometricAction K n m a) ∧ Full (incidenceAction K n m a) := by
  have g : Full (geometricAction K n m a) := by
    by_cases hp : Blocks.Primitive K n m a
    · obtain ⟨L,_,j,lo,hi,_,e,he⟩ := (schubert_primitive s hd hp).1
      exact full_subset lo hi he
    obtain ⟨j,lo,_,_,e,he⟩ := h.middle hp
    exact full_subset (by omega) (by rw [Fintype.card_fin]) he
  have p : SameAction (incidenceAction K n m a) (geometricAction K n m a)
      (fieldLifts (generic_rows K n m a) s.size) :=
    SameAction.of_equivariant (incidence_equivariant K a s.size)
  exact ⟨g,g.transfer p.symm⟩

omit [IsAlgClosed K] in
/-- At most three orbits on ordered pairs rule out synchronization
provided a recursive description exists. -/
theorem schubert_recursive_iff_full (hd : 0 < genericDegree K n m a)
    (small : (centers s).ncard ≤ 3) :
    Recursive (geometricAction K n m a) ↔
    Full (geometricAction K n m a) ∧ Full (incidenceAction K n m a) := by
  refine ⟨fun r => ?_,fun h => h.1.recursive⟩
  obtain ⟨⟨X⟩,_⟩ := Nat.card_pos_iff.mp hd
  have g : Full (geometricAction K n m a) := r.full (fun B C b c =>
    Blocks.invariant_chain s ⟨X.val,X.property⟩ small B C
      (invariant_iff.mp b) (invariant_iff.mp c))
  have p : SameAction (incidenceAction K n m a) (geometricAction K n m a)
      (fieldLifts (generic_rows K n m a) s.size) :=
    SameAction.of_equivariant (incidence_equivariant K a s.size)
  exact ⟨g,g.transfer p.symm⟩

/-- If the recursive class allowing synchronization fails, already in a
smaller or equal degree every inertia element fixing a clique fixes each
of its members. The quotient has degree greater than one. -/
theorem schubert_horizontal (hd : 0 < genericDegree K n m a)
    (bad : ¬ (Recursive (geometricAction K n m a) ∧
      Recursive (incidenceAction K n m a))) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : IsAlgClosed L)
      (ar : ι → ThreePlane.Pair.Arrows n L), Nonempty (PacketBridge K s ar) ∧
      HorizontalObstruction K ar (genericDegree K n m a) := by
  obtain ⟨L,_,_,_,ar,h,p⟩ := schubert_obstruction s hd true bad
  exact ⟨L,inferInstance,inferInstance,inferInstance,ar,h,p.horizontal⟩

/-- All positive-degree ordinary Grassmannian problems admit an exact
iterated subset presentation. Different fibers may be synchronized. -/
theorem schubert_recursive (hd : 0 < genericDegree K n m a) :
    Recursive (geometricAction K n m a) ∧ Recursive (incidenceAction K n m a) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨L,_,_,_,ar,_,horiz⟩ := schubert_horizontal s hd bad
  exact vertical_exists.no_horizontal _ horiz

open ThreePlane.Blocks

/-- Equivalence with an inclusion test on sets of central intersection
dimensions, using the actual pair and triple predicates. -/
theorem schubert_full_iff (hd : 0 < genericDegree K n m a) :
    (Full (geometricAction K n m a) ∧ Full (incidenceAction K n m a)) ↔
      ∀ T U, Admissible s T → Admissible s U → T ⊆ U ∨ U ⊆ T := by
  obtain ⟨⟨X⟩,_⟩ := Nat.card_pos_iff.mp hd
  have pos : ∃ P, Solution (geometricCell K ι n) a m P := ⟨X.val,X.property⟩
  let e := blockOrder s pos
  constructor
  · intro h T U hT hU
    have v := h.1.chain (decode s K hT) (decode s K hU)
      (invariant_iff.mpr (decode_invariant s K hT))
      (invariant_iff.mpr (decode_invariant s K hU))
    exact Or.imp
      (fun h => (e.symm.map_rel_iff' (a := ⟨T,hT⟩) (b := ⟨U,hU⟩)).mp h)
      (fun h => (e.symm.map_rel_iff' (a := ⟨U,hU⟩) (b := ⟨T,hT⟩)).mp h) v
  intro chain
  have g : Full (geometricAction K n m a) := by
    apply (schubert_recursive s hd).1.full
    intro B C b c
    have b' := invariant_iff.mp b
    have c' := invariant_iff.mp c
    exact Or.imp
      (fun h => (e.map_rel_iff' (a := ⟨B,b'⟩) (b := ⟨C,c'⟩)).mp h)
      (fun h => (e.map_rel_iff' (a := ⟨C,c'⟩) (b := ⟨B,b'⟩)).mp h)
      (chain _ _ (encoded_admissible s pos b') (encoded_admissible s pos c'))
  have p : SameAction (incidenceAction K n m a) (geometricAction K n m a)
      (fieldLifts (generic_rows K n m a) s.size) :=
    SameAction.of_equivariant (incidence_equivariant K a s.size)
  exact ⟨g,g.transfer p.symm⟩

/-- Here the full wreath conclusion is unconditional. -/
theorem schubert_full_small (hd : 0 < genericDegree K n m a)
    (small : (centers s).ncard ≤ 3 ∨ min k m ≤ 5 ∨ Fintype.card ι ≤ 3 ∧ min k m ≤ 8) :
    Full (geometricAction K n m a) ∧ Full (incidenceAction K n m a) := by
  apply (schubert_recursive_iff_full s hd _).mp (schubert_recursive s hd).1
  rcases small with h|h|⟨h,t⟩
  · exact h
  · have := rank_bound s
    omega
  have := rank_bound_three s h
  omega

/-- Geometric rank descent is sufficient for full independence.
The next theorem supplies this input for every balanced rank vector. -/
theorem schubert_full_of_rank (hd : 0 < genericDegree K n m a)
    (seed : ∀ (L : Type) [Field L] [Algebra K L] [IsAlgClosed L]
      (ar : ι → ThreePlane.Pair.Arrows n L), Nonempty (PacketBridge K s ar) →
        RankConstruction K ar) :
    Full (geometricAction K n m a) ∧ Full (incidenceAction K n m a) := by
  obtain ⟨L,_,_,_,ar,hi,⟨u⟩⟩ := packet_bridge K s
  have q : Problem K ar (ranks (heights s) k) := ⟨hi,euler_shape s⟩
  have card : genericDegree K n m a = Nat.card (Fiber ar (ranks (heights s) k)) :=
    Nat.card_congr u.equiv
  have g := (q.full_of_rank (seed L ar ⟨u⟩) (card ▸ hd)).transfer u.same.symm
  have p : SameAction (incidenceAction K n m a) (geometricAction K n m a)
      (fieldLifts (generic_rows K n m a) s.size) :=
    SameAction.of_equivariant (incidence_equivariant K a s.size)
  exact ⟨g,g.transfer p.symm⟩

/-- Unrestricted forward classification. The base of each wreath layer
is the entire product of the local symmetric groups on subsets.
This concerns permutation images on actual planes and incidence lifts. -/
theorem schubert_full (hd : 0 < genericDegree K n m a) :
    Full (geometricAction K n m a) ∧ Full (incidenceAction K n m a) :=
  schubert_full_of_rank s hd (fun _ _ _ _ ar _ => rankConstruction K ar)

/-- The admissible sets defined by the pair and triple predicates form
a chain without any restriction on the number of dimensions. -/
theorem schubert_chain (hd : 0 < genericDegree K n m a) :
    ∀ T U, Admissible s T → Admissible s U → T ⊆ U ∨ U ⊆ T :=
  (schubert_full_iff s hd).mp (schubert_full s hd)

end RecursiveClassification

section ExactClassification

open ThreePlane.Exchange ThreePlane.Exchange.Wreath

variable {G Ω : Type} [Group G] (π : G →* Equiv.Perm Ω)

/-- Occurrence up to permutation equivalence over a specified constant
field. The degree must be positive, including the one-point case. -/
theorem schubert_occurs_iff (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    (∃ ι : Type, ∃ (_ : Fintype ι) (n m k : ℕ) (a : ι → Fin k → ℕ),
      Shape a n m ∧ 0 < genericDegree K n m a ∧
      ((∃ e, SameAction (geometricAction K n m a) π e) ∨
       ∃ e, SameAction (incidenceAction K n m a) π e)) ↔ Full π := by
  constructor
  · rintro ⟨ι,t,n,m,k,a,s,hd,⟨_,h⟩|⟨_,h⟩⟩
    · exact (schubert_full s hd).1.transfer h
    exact (schubert_full s hd).2.transfer h
  intro h
  obtain ⟨ι,t,n,m,k,a,s,_,_,_,all⟩ := Realize.realize_both h
  obtain ⟨e,hg⟩ := (all K).1
  have full := h.transfer hg.symm
  exact ⟨ι,t,n,m,k,a,s,Nat.card_pos_iff.mpr ⟨full.nonempty,full.finite⟩,.inl ⟨e,hg⟩⟩

/-- A single list of nonempty partitions on a proper Grassmannian works
over every algebraically closed field of characteristic zero for both
actions, precisely for the full subset towers. -/
theorem schubert_classification :
    Full π ↔
    ∃ ι : Type, ∃ (_ : Fintype ι) (n m k : ℕ) (a : ι → Fin k → ℕ),
      Shape a n m ∧ 0 < k ∧ 0 < m ∧ (∀ i, ∃ t, 0 < a i t) ∧
      ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
        0 < genericDegree K n m a ∧
        (∃ e, SameAction (geometricAction K n m a) π e) ∧
        ∃ e, SameAction (incidenceAction K n m a) π e := by
  constructor
  · intro h
    obtain ⟨ι,t,n,m,k,a,s,hk,hm,pos,all⟩ := Realize.realize_both h
    refine ⟨ι,t,n,m,k,a,s,hk,hm,pos,fun K _ _ _ => ?_⟩
    obtain ⟨e,hg⟩ := (all K).1
    have full := h.transfer hg.symm
    exact ⟨Nat.card_pos_iff.mpr ⟨full.nonempty,full.finite⟩,all K⟩
  rintro ⟨ι,t,n,m,k,a,s,_,_,_,all⟩
  obtain ⟨hd,⟨_,hg⟩,_⟩ := all (AlgebraicClosure ℚ)
  exact (schubert_full s hd).1.transfer hg

end ExactClassification

section Recovery

open ThreePlane.Exchange ThreePlane.Exchange.Wreath ThreePlane.Profile

variable {K ι : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ} (s : Shape a n m)

/-- The canonical list of layers, starting on the inside, is recovered
both by support on the invariant partitions and by distance counts at
any one solution. The same list works on the incidence lifts. -/
theorem schubert_tower (hd : 0 < genericDegree K n m a) :
    ∃! xs, Tower (geometricAction K n m a) xs ∧ Tower (incidenceAction K n m a) xs ∧
      Reads (geometricAction K n m a) xs ∧ Reads (incidenceAction K n m a) xs ∧
      genericDegree K n m a = towerDegree xs ∧
      imageOrder (geometricAction K n m a) = towerOrder xs ∧
      (centers s).ncard = offDiagonal xs + 1 ∧
      2 * offDiagonal xs ≤ min k m ∧
      (Fintype.card ι ≤ 3 → 3 * offDiagonal xs ≤ min k m) ∧
      ∀ P : ↥(solutions (geometricCell K ι n) a m),
        flagCounts s P = towerCounts xs ∧ decodeCounts (flagCounts s P) = some xs := by
  obtain ⟨xs,t,i,all⟩ := tower_of_shape K s hd
  obtain ⟨two,three⟩ := t.profile_bound s
  refine ⟨xs,⟨t,i,t.reads,i.reads,t.degree,t.order,t.central_count s,two,three,
    fun P => ⟨all P,(decode_flags s P xs).mpr t⟩⟩,fun ys h => h.1.unique t⟩

/-- Three complete tests for equivalence of permutation images, and the
exact ambiguity if only the unordered pair partition is used. -/
theorem schubert_recovery {L κ : Type} [Field L] [CharZero L] [IsAlgClosed L] [Fintype κ]
    {l o h : ℕ} {b : κ → Fin l → ℕ} (t : Shape b o h)
    (P : ↥(solutions (geometricCell K ι n) a m))
    (Q : ↥(solutions (geometricCell L κ o) b h)) :
    let π := geometricAction K n m a
    let ρ := geometricAction L o h b
    ∃ xs ys, Tower π xs ∧ Tower ρ ys ∧
      ((∃ e, SameAction π ρ e) ↔ flagCounts s P = flagCounts t Q) ∧
      ((∃ e, SameAction π ρ e) ↔ ∃ f, PartitionData π ρ f) ∧
      ((∃ e, SameAction π ρ e) ↔ (∃ f, PairData π ρ f) ∧ imageOrder π = imageOrder ρ) ∧
      ((∃ e, PairData π ρ e) ↔ expandSix xs = expandSix ys) ∧
      Nat.card {zs // Alternative π zs} = 2 ^ ambiguityCount (expandSix xs) := by
  obtain ⟨xs,u,_,_⟩ := tower_of_shape K s (Nat.card_pos_iff.mpr
    ⟨⟨P⟩,(geometric_cell_finite K s).1⟩)
  obtain ⟨ys,v,_,_⟩ := tower_of_shape L t (Nat.card_pos_iff.mpr
    ⟨⟨Q⟩,(geometric_cell_finite L t).1⟩)
  exact ⟨xs,ys,u,v,(flagCounts_classify s P t Q).symm,u.full.same_iff_partitionData v.full,
    u.full.same_iff_pairs_order v.full,u.pairData_iff v,u.alternative_count⟩

end Recovery

section Labeled

open ThreePlane.Exchange

variable {K ι : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ}

/-- For permutations on the given labels, the pair dimensions and
the triple dimensions on equilateral triples suffice. Equivalently
test the intersection over every subset. Both statements also hold
on the actual lifts, using the subspace represented by each lift. -/
theorem schubert_rank_table (s : Shape a n m) :
    (∀ σ : Equiv.Perm ↥(solutions (geometricCell K ι n) a m),
      ((∃ g, geometricAction K n m a g = σ) ↔ RankTest Subtype.val σ) ∧
      ((∃ g, geometricAction K n m a g = σ) ↔ AllIntersections Subtype.val σ)) ∧
    ∀ σ : Equiv.Perm (GeoPoints (schubertMap K n m a) (AlgebraicClosure (CellField K ι n))),
      let V := fun X : GeoPoints (schubertMap K n m a) (AlgebraicClosure (CellField K ι n)) =>
        underlying (universalRows K n a m) m X.val
      ((∃ g, incidenceAction K n m a g = σ) ↔ RankTest V σ) ∧
      ((∃ g, incidenceAction K n m a g = σ) ↔ AllIntersections V σ) :=
  ⟨flag_rank_table s,incidence_rank_table s⟩

end Labeled

section TripleQueries

open ThreePlane.Exchange ThreePlane.Exchange.Wreath

variable {K ι : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ}

/-- Sharp number of triple ranks after the pair comparisons. The
adaptive bound concerns an oracle for ranks at the permuted triples.
Every ambiguous parent contributes separately. -/
theorem schubert_rank_queries (s : Shape a n m)
    (P : ↥(solutions (geometricCell K ι n) a m)) :
    ∃ xs, decodeCounts (flagCounts s P) = some xs ∧
      Tower (geometricAction K n m a) xs ∧ Tower (incidenceAction K n m a) xs ∧
      (geometricAction K n m a).range.relIndex (pairRanks flagPlane) = 2 ^ mirrorCount xs ∧
      (incidenceAction K n m a).range.relIndex (pairRanks incidentPlane) = 2 ^ mirrorCount xs ∧
      SharpTests flagPlane (geometricAction K n m a) (mirrorCount xs) ∧
      SharpTree flagPlane (geometricAction K n m a) (mirrorCount xs) ∧
      SharpTests incidentPlane (incidenceAction K n m a) (mirrorCount xs) ∧
      SharpTree incidentPlane (incidenceAction K n m a) (mirrorCount xs) := by
  obtain ⟨xs,t⟩ := (schubert_full s (Nat.card_pos_iff.mpr
    ⟨⟨P⟩,(geometric_cell_finite K s).1⟩)).1.tower
  have h := (decode_flags s P xs).mpr t
  obtain ⟨gi,ii,_⟩ := decoded_pair_index s P h
  obtain ⟨⟨gu,gt⟩,acc⟩ := decoded_test_count s P h
  exact ⟨xs,h,t,(decode_incidence s P xs).mp h,gi,ii,gu,gt,acc⟩

end TripleQueries

end ThreePlane.Place
