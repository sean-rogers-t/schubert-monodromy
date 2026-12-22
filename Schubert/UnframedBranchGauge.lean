module

public import Schubert.SurvivingPivot
public import Schubert.NormalizedDivisor

@[expose] public section

/-!
# Removing the choice of input bases on the ramification divisor

Write each input in graph coordinates as a nonzero marked vector and
a matrix of remaining columns. Normalize the vector to have its chosen
entry equal to one. Normalize the lower columns at any nonsingular row
minor and then remove the component on the mark from each upper lift.
The normalized coefficients of the marked column are zero.
-/

noncomputable section
namespace Schubert.BranchChart
open FrameMap Intrinsic Matrix Module Augmented Framed MvPolynomial

variable {k K E α β ι : Type*} [Field k] [Field K] [Algebra k K] [Field E]
  [Fintype β] {a : ι → ℕ}


abbrev Tails (β : Type*) [Fintype β] (a : ι → ℕ) (i : ι) :=
  Fin (Fintype.card β - a i)

abbrev Pivots (β : Type*) [Fintype β] (a : ι → ℕ) :=
  ∀ i, Tails β a i ↪ β

def block (z : SFrame K α β a) (q : Pivots β a) (i : ι) :
    Matrix (Tails β a i) (Tails β a i) K :=
  Matrix.of fun j => z.2.2.2 i (q i j)

structure Canonical (w : SFrame K α β a) (p : ι → α) (q : Pivots β a) : Prop where
  zero : w.1.2 = 0
  mark : ∀ i, w.2.1 i (p i) = 1
  tail : ∀ i, block w q i = 1
  lift : ∀ i, w.2.2.1 i (p i) = 0

/-- Exact reconstruction formulas. Only the slots on which the normalized
vector is prescribed need to store the change of basis. -/
structure Gauge (z w : SFrame K α β a) (p : ι → α) (q : Pivots β a)
    : Prop extends Canonical w p q where
  graph : z.1.1 = w.1.1
  scale : ∀ i, z.2.1 i (p i) ≠ 0
  det : ∀ i, IsUnit (block z q i).det
  mark_eq : ∀ i, z.2.1 i = z.2.1 i (p i) • w.2.1 i
  tail_eq : ∀ i, z.2.2.2 i = w.2.2.2 i * block z q i
  lift_eq : ∀ i, z.2.2.1 i =
    w.2.2.1 i * block z q i + vecMulVec (w.2.1 i) (z.2.2.1 i (p i))

variable {z w : SFrame K α β a} {p : ι → α} {q : Pivots β a}

theorem exists_pivots (z : SFrame K α β a) (tails : ∀ i, Function.Injective (z.2.2.2 i).mulVec) :
    ∃ q : Pivots β a, ∀ i, IsUnit (block z q i).det := by
  let f := fun (i : ι) (r : β) => (LinearMap.proj r).comp (z.2.2.2 i).mulVecLin
  have sep (i : ι) (x : Tails β a i → K) (h : ∀ j, f i j x = 0) : x = 0 :=
    tails i ((funext h).trans (mulVec_zero _).symm)
  choose q hq using fun i => Reindex.separating_subfamily (α:=Tails β a i) (f i) (sep i)
    (finrank_pi K)
  refine ⟨q,fun i => ?_⟩
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  apply (injective_iff_map_eq_zero (block z q i).mulVecLin).mpr
  exact fun x hx => hq i x (fun j => congrFun hx j)

theorem normalize (z : SFrame K α β a)
    (marks : ∀ i, z.2.1 i ≠ 0) (tails : ∀ i, Function.Injective (z.2.2.2 i).mulVec) :
    ∃ p q, ∃ w : SFrame K α β a, Gauge z w p q := by
  choose p hp using fun i => Function.ne_iff.mp (marks i)
  obtain ⟨q,hq⟩ := exists_pivots z tails
  let v := fun i => (z.2.1 i (p i))⁻¹ • z.2.1 i
  let B := fun i => z.2.2.2 i * (block z q i)⁻¹
  let U := fun i => (z.2.2.1 i - vecMulVec (v i) (z.2.2.1 i (p i))) * (block z q i)⁻¹
  let w : SFrame K α β a := ((z.1.1,0),v,U,B)
  have mark (i) : v i (p i) = 1 := inv_mul_cancel₀ (hp i)
  refine ⟨p,q,w,⟨⟨rfl,mark,?_,?_⟩,rfl,hp,hq,?_,?_,?_⟩⟩
  · intro i
    ext j l
    exact congrArg (fun M => M j l) (Matrix.mul_nonsing_inv _ (hq i))
  · intro i
    funext j
    change U i (p i) j = 0
    simp [U,Matrix.mul_apply,vecMulVec,mark]
  · intro i
    exact (smul_inv_smul₀ (hp i) (z.2.1 i)).symm
  · intro i
    exact (Matrix.nonsing_inv_mul_cancel_right _ _ (hq i)).symm
  · intro i
    change _ = U i * _ + vecMulVec (v i) _
    unfold U
    rw [Matrix.nonsing_inv_mul_cancel_right _ _ (hq i),sub_add_cancel]

theorem Canonical.slice [DecidableEq β] (c : Canonical w p q) :
    Slice.Normalized w.2.1 (equations w) p (fun i => q i) := by
  refine ⟨c.mark,fun i j l => ?_⟩
  rw [← FrameMap.coeffs]
  change block w q i j l = _
  rw [c.tail,Matrix.one_apply]
  simp only [eq_comm]

end Schubert.BranchChart
