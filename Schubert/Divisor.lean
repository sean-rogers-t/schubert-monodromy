module

public import Schubert.NormalizedPrime
public import Schubert.FrameInputs
public import Schubert.Differential
public import Schubert.Decode

@[expose] public section

/-!
# Main theorem for a prime divisor of a normalized incidence chart

Read the graph of the solution and the lifts defining the actual inputs
from the remaining free coordinates. There is no unrelated finite problem
or preassigned rank data in the hypotheses. The prime P is arbitrary.
-/

noncomputable section
namespace Schubert.Chart
open Matrix Module MvPolynomial Framed Augmented Derivative Slice

variable {k K ι α β : Type*} [Field k] [Field K]
  [Fintype ι] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [DecidableEq ι]
  {a : ι → ℕ} (p : ι → α) (q : ∀ i, Fin (Fintype.card β - a i) → β)

/-- Parameters of the plane X and the lifts modulo each marked line.
The pivot entry of each lift is set to zero. -/
abbrev Extra (β : Type*) [Fintype β] (a : ι → ℕ) (p : ι → α) :=
  (β × α) ⊕ (Σ i, {r : α // r ≠ p i} × Fin (Fintype.card β - a i))

abbrev Variables (p : ι → α) (q : ∀ i, Fin (Fintype.card β - a i) → β) :=
  Index p q (Extra β a p)

def graph (z : Variables p q → K) : Matrix β α K :=
  Matrix.of fun r t => decodeExtra p q z (.inl (r,t))

def lifts (z : Variables p q → K) (i : ι) :
    Matrix α (Fin (Fintype.card β - a i)) K :=
  Matrix.of fun r h => if hr : r ≠ p i then decodeExtra p q z (.inr ⟨i,⟨r,hr⟩,h⟩) else 0

def data (z : Variables p q → K) : ι → Submodule K ((α → K) × (β → K)) :=
  ChartInputs.inputs (decodeMarks p q z) (decodeRows p q z) (graph p q z).mulVecLin
    (fun i => (lifts p q z i).mulVecLin)

/-- A framed lift with arbitrary choices of the marked-column coefficients. -/
def source (z : Variables p q → K) (l : ∀ i, Fin (Fintype.card β - a i) → K) :
    FrameMap.Source K α β (fun i => Fintype.card β - a i) :=
  ((graph p q z,l),decodeMarks p q z,lifts p q z,FrameInputs.rows (decodeRows p q z))

omit [Fintype ι] [DecidableEq ι] in
theorem input_frames (z : Variables p q → K) (l : ∀ i, Fin (Fintype.card β - a i) → K) (i : ι) :
    data p q z i = LinearMap.range (FrameInputs.frame (FrameMap.forget (source p q z l)) i) :=
  FrameInputs.inputs_eq_rows _ _ _ l _ i

/-- The restricted polynomial of the differential block. -/
def J (k : Type*) [Field k] (e : (ι × β) ≃ Out α β ι a) :
    MvPolynomial (Variables p q) k :=
  equation k (Extra β a p) p q e

/-- The common candidate for all surviving primes on this chart. -/
def component (k : Type*) [Field k] :
    Ideal (MvPolynomial (Variables p q) k) :=
  RingHom.ker (aeval (rationalPoint k (Extra β a p) p q) :
    MvPolynomial (Variables p q) k →ₐ[k]
      FractionRing (Param.RingP k α β ι (Extra β a p) a)).toRingHom

/-- Every height-one component of J whose generic input has finitely
many solutions equals a fixed prime, occurs simply, and has a purely
transcendental function field. The block has corank one and the relation
has full support. This assertion allows there to be no such component. -/
theorem ramification_divisor [Infinite k] (e : (ι × β) ≃ Out α β ι a)
    (inj : ∀ i, Function.Injective (q i))
    (pos : ∀ i, 0 < a i) (sizes : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (P : Ideal (MvPolynomial (Variables p q) k)) [P.IsPrime]
    (height : P.height = 1) (contains : J p q k e ∈ P)
    (finite : Finite (Solutions (Fintype.card α) (data p q (genericCoords P)))) :
    let z := genericCoords P
    let F := FractionRing (MvPolynomial (Variables p q) k ⧸ P)
    let v := decodeMarks p q z
    let N := decodeRows p q z
    P = component p q k ∧
    (∃ f, P = Ideal.span {f} ∧ f ∣ J p q k e ∧ ¬ f ^ 2 ∣ J p q k e) ∧
    (∃ l : Variables p q, AlgebraicIndependent k (fun j : {j // j ≠ l} => z j) ∧
      IntermediateField.adjoin k (Set.range (fun j : {j // j ≠ l} => z j)) = ⊤) ∧
    finrank F (LinearMap.ker (matrix e v N).mulVecLin) = 1 ∧
    LinearMap.range (Stacked.marks v Finset.univ) = ⊤ ∧
    ∃ u : ι → β → F, u ≠ 0 ∧ (∀ i, u i ≠ 0) ∧
      (∀ r, ∑ i, u i r • v i = 0) ∧ ∀ i, N i (u i) = 0 := by
  let z := genericCoords P
  let F := FractionRing (MvPolynomial (Variables p q) k ⧸ P)
  let _ : Infinite F := Infinite.of_injective (algebraMap k F) (algebraMap k F).injective
  let v := decodeMarks p q z
  let N := decodeRows p q z
  let other := decodeExtra p q z
  have norm := decode_norm p q z inj
  have dataOK := ChartInputs.fiber (graph p q z).mulVecLin
    (fun i => (lifts p q z i).mulVecLin) norm sizes total finite
  have hz : coords v N other p q = z := decode_coords p q z
  have gen : GenericDivisor k (coords v N other p q) := hz.symm ▸ genericPoint P height
  have hker : RingHom.ker (aeval (coords v N other p q) :
      MvPolynomial (Variables p q) k →ₐ[k] F).toRingHom = P := by
    rw [hz]
    exact ker_genericCoords P
  have sing : aeval (coords v N other p q) (equation k (Extra β a p) p q e) = 0 := by
    rw [← hker] at contains
    exact contains
  have uniq := Slice.unique_prime e norm gen dataOK pos sing
  rw [hker] at uniq
  obtain ⟨⟨f,hf,simple⟩,rat,rest⟩ := Slice.divisor_theorem e norm gen dataOK pos sing
  rw [hz] at rat
  refine ⟨uniq,⟨f,?_,simple⟩,rat,rest⟩
  rw [← hker]
  ext b
  rw [Ideal.mem_span_singleton]
  exact hf b

end Schubert.Chart
