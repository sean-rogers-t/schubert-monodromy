module

public import Schubert.SliceTests
public import Schubert.Rational
public import Schubert.Multiplicity

@[expose] public section

/-!
# Reducedness and rationality without auxiliary frame variables

The variables here are precisely the free entries in the pivot chart,
together with extra affine parameters. The detecting line moves a
nonpivot equation entry. Its determinant gives both a multiplicity-one
test and a rational inverse for the eliminated coordinate.
-/

noncomputable section
namespace Schubert.Slice
open Matrix Module Derivative Framed Augmented MvPolynomial

variable {k K α β ι δ V : Type*} [Field k] [Field K] [Algebra k K] [Infinite K]
  [Fintype ι] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq ι] [DecidableEq β]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {a : ι → ℕ} {v : ι → α → K} {N : Equations K ι β a} {extra : δ → K}
  {p : ι → α} {q : ∀ i, Fin (Fintype.card β - a i) → β}
  {inc : (α → K) →ₗ[K] V} {inputs : ι → Submodule K V}

/-- The actual polynomial in the free entries of this chart. -/
def equation (k δ : Type*) [Field k] (p : ι → α)
    (q : ∀ i, Fin (Fintype.card β - a i) → β) (e : (ι × β) ≃ Out α β ι a) :
    MvPolynomial (Index p q δ) k :=
  restrict k p q δ (jacobian k δ e)

/-- No chosen relation, corank assumption, or extra genericity of
subspaces appears in this statement. The prime is given by the kernel
of evaluation of the free coordinates in their function field. -/
theorem divisor_theorem (e : (ι × β) ≃ Out α β ι a)
    (norm : Normalized v N p q) (prime : GenericDivisor k (coords v N extra p q))
    (fiber : FiberData inc inputs a v (Fintype.card β))
    (pos : ∀ i, 0 < a i)
    (singular : aeval (coords v N extra p q) (equation k δ p q e) = 0) :
    (∃ f : MvPolynomial (Index p q δ) k,
      (∀ P : MvPolynomial (Index p q δ) k, aeval (coords v N extra p q) P = 0 ↔ f ∣ P) ∧
      f ∣ equation k δ p q e ∧ ¬ f ^ 2 ∣ equation k δ p q e) ∧
    (∃ l : Index p q δ,
      AlgebraicIndependent k (fun j : {j // j ≠ l} => coords v N extra p q j) ∧
      IntermediateField.adjoin k
        (Set.range (fun j : {j // j ≠ l} => coords v N extra p q j)) = ⊤) ∧
    finrank K (LinearMap.ker (matrix e v N).mulVecLin) = 1 ∧
    LinearMap.range (Stacked.marks v Finset.univ) = ⊤ ∧
    ∃ u : ι → β → K, u ≠ 0 ∧ (∀ i, u i ≠ 0) ∧
      (∀ r, ∑ i, u i r • v i = 0) ∧ ∀ i, N i (u i) = 0 := by
  classical
  have total := fiber.total
  rw [finrank_pi] at total
  obtain ⟨g,b,fr⟩ := exists_frames (α := α) N norm.surj pos fiber.sizes total
  rw [equation, norm.eval, aeval_jacobian] at singular
  obtain ⟨y,hy,hl⟩ := singular_left (matrix e v N) singular
  obtain ⟨all,spans,one⟩ := transfer_of_tests e (tests norm prime) fiber fr y hy hl
  let u : ι → β → K := fun i r => y (i,r)
  have hu : u ≠ 0 := by
    intro hh
    apply hy
    funext ⟨l,r⟩
    exact congrFun (congrFun hh l) r
  obtain ⟨rel,hN⟩ := (left_iff e v N u).mp hl
  obtain ⟨i,h,r,hfree,c,hc,hline⟩ :=
    transverse_line_with e v N (fun i r => ∀ j, r ≠ q i j) spans y
      (fun i => nonpivot norm i (u i) (all i) (hN i)) hl one
  let l : Index p q δ := ⟨.inl (.inr (⟨i,h⟩,r)),hfree⟩
  let z := coords v N extra p q
  have line (t : K) : aeval (Function.update z l (z l + t)) (equation k δ p q e) = t*c := by
    rw [equation, norm.eval_update]
    change aeval (Function.update (coordinates v N extra) l.val
      (coordinates v N extra l.val + t)) (jacobian k δ e) = _
    rw [update_eq_line]
    exact (aeval_jacobian_line k e v N extra i h r t).trans (hline t)
  obtain ⟨simple,indep,gen⟩ := prime.simple_rational _ l c hc line
  exact ⟨simple,⟨l,indep,gen⟩,one,spans,u,hu,all,rel,hN⟩

end Schubert.Slice
