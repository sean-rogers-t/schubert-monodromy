module

public import ThreeGlobal.ExchangeLRJointSweep
public import ThreeGlobal.ExchangeAction
public import ThreeGlobal.ExchangeRank

/-!
# Exact pair and nested packet tests

The rank-three input to the test specifies the two packet ranks and their
intersection rank, with no balance condition. In particular an inclusion
witness need not have a prescribed finite fiber.
-/

@[expose] public section
namespace ThreePlane.Exchange.Algorithm.Joint

open ThreePlane.Pair ThreePlane.Profile Matrix Module

variable {K L ι : Type} [Field K] [Field L] {n : ℕ} {ar : ι → Arrows n L}
    {l r d : VectorZ ι n}

private theorem represents_actual (P : Fiber ar l) (Q : Fiber ar r) :
    ∃ x, Represents l r (rk (P.val ⊓ Q.val)) ar x := by
  let u := rk (P.val ⊓ Q.val)
  have hf : ∀ v, feasible l r u v := by
    rw [← P.property.2,← Q.property.2]
    exact feasible_actual P.val Q.val
  have a (v : ArmVertex ι n) : ∃ g : GeneralLinearGroup (Fin (armDim v)) L,
      (first l L v).map g.val.mulVecLin = P.val v ∧
      (second l r u L v).map g.val.mulVecLin = Q.val v := by
    obtain ⟨hl,hr,hi⟩ := sizes l r u L hf v
    exact Joint.align_planes (Int.ofNat_inj.mp (hl.trans (congrFun P.property.2 v).symm))
      (Int.ofNat_inj.mp (hr.trans (congrFun Q.property.2 v).symm)) rfl rfl
      (Int.ofNat_inj.mp hi)
  choose g gl gr using a
  let M := fun b => pullMatrix (g (armSource b)) (g (armTarget b)) (matrixOf ar b)
  have ok (b : ArmArrow ι n) : ∀ i j, M b i j ≠ 0 → allowed l r u ⟨b,i,j⟩ := by
    apply (allowed_iff _ _ _ b (M b)).mpr
    constructor
    · apply carries_pull
      rw [gl,gl]
      exact P.property.1 b
    · apply carries_pull
      rw [gr,gr]
      exact Q.property.1 b
  let x : Vars ι n → L := Sum.elim (fun t => (g t.1).val t.2.1 t.2.2)
    (fun t => M t.1 t.2.1 t.2.2)
  refine ⟨x,fun b => ?_,fun v => (g v).isUnit⟩
  have hm : block l r u x b = M b := by
    ext i j
    change (if allowed l r u ⟨b,i,j⟩ then M b i j else 0) = M b i j
    split
    · rfl
    next hn => exact (by_contra fun h => hn (ok b i j h)).symm
  change vertexMatrix x _ * block l r u x b * _ = _
  rw [hm]
  exact sweep_pull (g (armSource b)) (g (armTarget b)) (matrixOf ar b)

private theorem actual_of_represents (hf : ∀ v, feasible l r d v)
    (x : Vars ι n → L) (h : Represents l r d ar x) :
    ∃ P : Fiber ar l, ∃ Q : Fiber ar r, rk (P.val ⊓ Q.val) = d := by
  let P : Packet ι n L := fun v => (first l L v).map (vertexMatrix x v).mulVecLin
  let Q : Packet ι n L := fun v => (second l r d L v).map (vertexMatrix x v).mulVecLin
  have hi (v) : Function.Injective (vertexMatrix x v).mulVecLin :=
    Matrix.mulVec_injective_of_isUnit (h.2 v)
  have ranks (v) : rk P v = l v ∧ rk Q v = r v ∧ rk (P ⊓ Q) v = d v := by
    have hm (U : Submodule L (Fin (armDim v) → L)) :
        (finrank L ↥(U.map (vertexMatrix x v).mulVecLin) : ℤ) = finrank L U :=
      congrArg Nat.cast (Submodule.equivMapOfInjective _ (hi v) U).finrank_eq.symm
    have hh : P v ⊓ Q v =
        (first l L v ⊓ second l r d L v).map (vertexMatrix x v).mulVecLin :=
      (Submodule.map_inf _ (hi v)).symm
    obtain ⟨hl,hr,hd⟩ := sizes l r d L hf v
    refine ⟨(hm _).trans hl,(hm _).trans hr,?_⟩
    exact (congrArg (fun U : Submodule L (Fin (armDim v) → L) => (finrank L U : ℤ)) hh).trans
      ((hm _).trans hd)
  have hc (b : ArmArrow ι n) :
      Carries (matrixOf ar b) (P (armSource b)) (P (armTarget b)) ∧
      Carries (matrixOf ar b) (Q (armSource b)) (Q (armTarget b)) := by
    have ok : ∀ i j, block l r d x b i j ≠ 0 → allowed l r d ⟨b,i,j⟩ := by
      intro i j hij
      by_contra hn
      exact hij (ite_eq_right hn)
    obtain ⟨hl,hr⟩ := (allowed_iff l r d b (block l r d x b)).mp ok
    rw [← h.1 b]
    exact ⟨carries_sweep _ _ hl,carries_sweep _ _ hr⟩
  exact ⟨⟨P,fun b => (hc b).1,funext fun v => (ranks v).1⟩,
    ⟨Q,fun b => (hc b).2,funext fun v => (ranks v).2.1⟩,funext fun v => (ranks v).2.2⟩

variable [Fintype ι] [Encodable ι] [DecidableEq ι]

def nested (l r : VectorZ ι n) : Bool := pair l r l

def distinct (r d : VectorZ ι n) : Bool := decide (d ≠ r) && pair r r d

variable [CharZero K] [Algebra K L] [IsAlgClosed L]

theorem pair_iff (ha : AlgebraicIndependent K (entries ar)) (l r d : VectorZ ι n) :
    pair l r d = true ↔
      ∃ P : Fiber ar l, ∃ Q : Fiber ar r, rk (P.val ⊓ Q.val) = d := by
  rw [pair_iff_represents l r d ha]
  constructor
  · rintro ⟨hf,x,h⟩
    exact actual_of_represents hf x h
  rintro ⟨P,Q,rfl⟩
  refine ⟨?_,represents_actual P Q⟩
  have hp := feasible_actual P.val Q.val
  rw [P.property.2,Q.property.2] at hp
  exact hp

theorem nested_iff (ha : AlgebraicIndependent K (entries ar)) (l r : VectorZ ι n) :
    nested l r = true ↔ ∃ P : Fiber ar l, ∃ Q : Fiber ar r, P.val ≤ Q.val := by
  rw [nested,pair_iff ha]
  constructor
  · rintro ⟨P,Q,h⟩
    exact ⟨P,Q,inf_eq_left.mp (eq_of_rk_le inf_le_left (P.property.2.trans h.symm).le)⟩
  rintro ⟨P,Q,h⟩
  exact ⟨P,Q,by rw [inf_eq_left.mpr h,P.property.2]⟩

theorem distinct_iff (ha : AlgebraicIndependent K (entries ar)) (r d : VectorZ ι n) :
    distinct r d = true ↔
      ∃ P Q : Fiber ar r, P ≠ Q ∧ rk (P.val ⊓ Q.val) = d := by
  rw [distinct,Bool.and_eq_true,decide_eq_true_eq,pair_iff ha]
  constructor
  · rintro ⟨ne,P,Q,rfl⟩
    exact ⟨P,Q,fun h => ne (by rw [h,inf_idem,Q.property.2]),rfl⟩
  rintro ⟨P,Q,ne,rfl⟩
  refine ⟨fun h => ne (Subtype.ext ?_),P,Q,rfl⟩
  exact (eq_of_rk_le inf_le_left (P.property.2.trans h.symm).le).symm.trans
    (eq_of_rk_le inf_le_right (Q.property.2.trans h.symm).le)

end ThreePlane.Exchange.Algorithm.Joint
