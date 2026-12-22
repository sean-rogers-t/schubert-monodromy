module

public import Schubert.Transverse
public import Schubert.Discriminant
public import Schubert.Transfer
public import Schubert.ChooseFrames

@[expose] public section

/-!
# Multiplicity one at a height-one prime of the framed chart

A prime containing the raw determinant, with full equation ranks
and a finite incidence fiber, divides the polynomial exactly once.
All dimensions, supports, frames and choices of a line are derived.
-/

namespace Schubert.Augmented
open Module Matrix Framed Derivative MvPolynomial

theorem singular_left {K J : Type*} [Field K] [Fintype J] [DecidableEq J]
    (M : Matrix J J K) (hd : M.det = 0) : ∃ y, y ≠ 0 ∧ y ᵥ* M = 0 := by
  by_contra h
  have hi : Function.Injective (fun y => y ᵥ* M) := by
    intro u v he
    change u ᵥ* M = v ᵥ* M at he
    by_contra hne
    exact h ⟨u - v, sub_ne_zero.mpr hne, by rw [sub_vecMul, he, sub_self]⟩
  have unit := M.isUnit_iff_isUnit_det.mp (vecMul_injective_iff_isUnit.mp hi)
  exact unit.ne_zero hd

variable {k K ι α β δ V : Type*} [Field k] [Field K] [Algebra k K] [Infinite K]
  [Fintype ι] [Fintype α] [Fintype β] [DecidableEq ι] [DecidableEq α] [DecidableEq β]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {a : ι → ℕ} {v : ι → α → K} {N : Equations K ι β a} {extra : δ → K}
  {inc : (α → K) →ₗ[K] V} {inputs : ι → Submodule K V}

/-- Conclusions used for both reducedness and the prime comparison.
The first line gives the actual ideal and the multiplicity of its generator.
The last lines yield the data to parametrize the component. -/
theorem divisor_theorem (e : (ι × β) ≃ Out α β ι a)
    (prime : GenericDivisor k (coordinates v N extra))
    (fiber : FiberData inc inputs a v (Fintype.card β))
    (pos : ∀ i, 0 < a i) (rows : ∀ i, Function.Surjective (N i))
    (singular : aeval (coordinates v N extra) (jacobian k δ e) = 0) :
    (∃ f : MvPolynomial (Labels α β ι δ a) k,
      (∀ p : MvPolynomial (Labels α β ι δ a) k, aeval (coordinates v N extra) p = 0 ↔ f ∣ p) ∧
      f ∣ jacobian k δ e ∧ ¬ f ^ 2 ∣ jacobian k δ e) ∧
    finrank K (LinearMap.ker (matrix e v N).mulVecLin) = 1 ∧
    LinearMap.range (Stacked.marks v Finset.univ) = ⊤ ∧
    ∃ u : ι → β → K, u ≠ 0 ∧ (∀ i, u i ≠ 0) ∧
      (∀ r, ∑ i, u i r • v i = 0) ∧ ∀ i, N i (u i) = 0 := by
  have total := fiber.total
  rw [finrank_pi] at total
  obtain ⟨g,b,fr⟩ := exists_frames (α := α) N rows pos fiber.sizes total
  rw [aeval_jacobian] at singular
  obtain ⟨y,hy,hl⟩ := singular_left (matrix e v N) singular
  obtain ⟨all,spans,one⟩ := transfer e prime fiber fr y hy hl
  obtain ⟨i,h,r,c,hc,line⟩ := transverse_line e v N spans y all hl one
  let u : ι → β → K := fun i r => y (i,r)
  have hu : u ≠ 0 := by
    intro hh
    apply hy
    funext ⟨l,q⟩
    exact congrFun (congrFun hh l) q
  exact ⟨jacobian_simple e prime i h r hc line,one,spans,u,hu,all,(left_iff e v N u).mp hl⟩

end Schubert.Augmented
