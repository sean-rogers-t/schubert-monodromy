module

public import Schubert.MovingPrime
public import Schubert.Birational
public import Schubert.BranchPrime
public import Schubert.FiniteFrames

@[expose] public section

/-!
# Ramification divisor of the moving-frame map

For a surviving source prime in characteristic zero, the actual image
coordinates give a prime divisor with the same function field. Its
equation pulls back with order exactly two along the source prime.
All claims concern the displayed affine charts.
-/

noncomputable section
namespace Schubert.FrameMap
open Module Matrix MvPolynomial Framed Derivative Augmented

variable {k K α β ι : Type*} [Field k] [Field K] [Algebra k K]
  [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

omit [Fintype ι] in
theorem values_range (z : SFrame K α β a) :
    Set.range (values z) = targetEntries (forget z) := by
  ext t
  constructor
  · rintro ⟨(⟨i,r⟩ | ⟨i,r⟩ | ⟨i,r,j⟩ | ⟨i,r,j⟩),rfl⟩
    · exact .inl (.inl (.inl ⟨i,r,rfl⟩))
    · exact .inl (.inl (.inr ⟨i,r,rfl⟩))
    · exact .inl (.inr ⟨i,r,j,rfl⟩)
    · exact .inr ⟨i,r,j,rfl⟩
  · rintro (((⟨i,r,rfl⟩ | ⟨i,r,rfl⟩) | ⟨i,r,j,rfl⟩) | ⟨i,r,j,rfl⟩)
    · exact ⟨.inl (i,r),rfl⟩
    · exact ⟨.inr (.inl (i,r)),rfl⟩
    · exact ⟨.inr (.inr (.inl ⟨i,r,j⟩)),rfl⟩
    · exact ⟨.inr (.inr (.inr ⟨i,r,j⟩)),rfl⟩

variable [CharZero K] [DecidableEq β] [DecidableEq ι] [DecidableEq α]
    {e : (ι × β) ≃ Out α β ι a} {z : SFrame K α β a}

/-- The branch image has height one, and its actual entries generate
the full source divisor field by fractions. -/
theorem Survives.branch (h : Survives k e z) : GenericDivisor k (values z) := by
  obtain ⟨_,⟨l,ind,gen⟩,_,_,y,ne,_,hl⟩ := h.local_data
  have alg := algebraic_of_finite_fiber z h.prime h.geometric
  have bir := birational e z h.prime alg y ne hl (fun w => h.unique_ramified w)
  apply image_divisor (entries z) l ind gen (values z) (sizes_eq e)
  · rw [values_range]
    exact alg
  · rw [values_range]
    exact bir

/-- Exact ramification order of the branch equation in the source
polynomial ring. Here f and b generate the full vanishing ideals at the
two generic points. No chosen parameter or local normal form is assumed. -/
theorem Survives.index_two (h : Survives k e z) :
    ∃ (f : MvPolynomial (SrcIdx α β a) k) (b : MvPolynomial (TgtIdx α β a) k),
      (∀ p : MvPolynomial (SrcIdx α β a) k, aeval (entries z) p = 0 ↔ f ∣ p) ∧
      (∀ p : MvPolynomial (TgtIdx α β a) k, aeval (values z) p = 0 ↔ b ∣ p) ∧
      (f ∣ jacobian k (Extra α β a) e ∧ ¬ f ^ 2 ∣ jacobian k (Extra α β a) e) ∧
      (f ^ 2 ∣ aeval (polynomials k α β a) b ∧ ¬ f ^ 3 ∣ aeval (polynomials k α β a) b) := by
  obtain ⟨⟨f,hf,first,simple⟩,_⟩ := h.local_data
  obtain ⟨b,hb,j,hj⟩ := h.branch.regular_generator
  obtain ⟨p,hp,i,hi⟩ := h.prime.regular_generator
  have alg := algebraic_of_finite_fiber z h.prime h.geometric
  refine ⟨f,b,hf,hb,⟨first,simple⟩,Branch.pullback_order_two (entries z)
    (polynomials k α β a) f _ hf ⟨p,(hp p).mpr (dvd_refl p),i,hi⟩ first simple
      (velocity_polynomial e z h.prime alg h.ramified) (scaled_polynomial e) b ?_ ⟨j,?_⟩⟩
  · rw [eval_pullback]
    exact (hb b).mpr (dvd_refl b)
  · rw [eval_pullback]
    exact hj

/-- There is exactly one ramified lift in these frames after *any*
field extension of the source function field. -/
theorem Survives.exactly_one (h : Survives k e z) (E : Type*) [Field E] [Algebra K E] :
    ∃! w : SFrame E α β a, forget w = mapTarget E (forget z) ∧
      ¬ Function.Surjective (differential w) := by
  obtain ⟨_,_,_,_,y,ne,_,hl⟩ := h.local_data
  exact ⟨mapSource E z, ⟨map_forget E z, ramified_map e z y ne hl⟩,
    fun w hw => h.unique_ramified w hw.1 hw.2⟩

/-- A single entry point for the geometric conclusions on this chart.
See also Survives.unique_prime for independence of the component from z
and Survives.unique_ramified for the same uniqueness over any extension. -/
theorem ramification_divisor (h : Survives k e z) :
    GenericDivisor k (values z) ∧
    (∃ l : SrcIdx α β a, AlgebraicIndependent k (fun j : {j // j ≠ l} => entries z j) ∧
      IntermediateField.adjoin k (Set.range (fun j : {j // j ≠ l} => entries z j)) = ⊤) ∧
    (∃ (f : MvPolynomial (SrcIdx α β a) k) (b : MvPolynomial (TgtIdx α β a) k),
      (∀ p : MvPolynomial (SrcIdx α β a) k, aeval (entries z) p = 0 ↔ f ∣ p) ∧
      (∀ p : MvPolynomial (TgtIdx α β a) k, aeval (values z) p = 0 ↔ b ∣ p) ∧
      (f ∣ jacobian k (Extra α β a) e ∧ ¬ f ^ 2 ∣ jacobian k (Extra α β a) e) ∧
      (f ^ 2 ∣ aeval (polynomials k α β a) b ∧ ¬ f ^ 3 ∣ aeval (polynomials k α β a) b)) ∧
    (¬ Function.Surjective (differential z)) ∧
    (∃! w : SFrame (AlgebraicClosure K) α β a,
      forget w = mapTarget (AlgebraicClosure K) (forget z) ∧
      ¬ Function.Surjective (differential w)) :=
  ⟨h.branch,h.local_data.2.1,h.index_two,h.ramified,h.exactly_one (AlgebraicClosure K)⟩

end Schubert.FrameMap
