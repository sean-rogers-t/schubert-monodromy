module

public import Schubert.UnmarkedJacobianKernel
public import Schubert.UnmarkedJacobianCorank

@[expose] public section

/-!
# The full vertical tangent space, without a line-locus hypothesis

At any solution, retain the restriction equations precisely at indices
where the intersection is a line. All other determinant equations have
zero first derivative. Thus rigidity forces the retained conditions to
have total weight at least the ambient tangent dimension.
-/

noncomputable section
namespace Schubert.FirstOrder
open Global Descent Witness DualNumber Intrinsic Module

universe u
variable {K α β ι : Type u} [Field K] [Fintype α] [Fintype β]
    {n : ℕ} {c : ι → ℕ} (H : Plane K α β n) (B : Inputs K α β c)

abbrev Thin (i : ι) : Prop :=
  finrank K (H.toSubmodule ⊓ (B i).toSubmodule : Submodule K _) = 1

abbrev selected : Inputs K α β (fun i : {i // Thin H B i} => c i.val) :=
  fun i => B i.val

variable (dim : 0 < Fintype.card α + Fintype.card β)
    (meets : ∀ i, Meets H.toSubmodule (B i).toSubmodule)

def discard (meets : ∀ i, Meets H.toSubmodule (B i).toSubmodule) :
    Vertical H B ≃ Vertical H (selected H B) := by
  refine Equiv.subtypeEquiv (Equiv.refl _) fun U => ?_
  constructor
  · exact fun h i => h i.val
  · intro h i
    by_cases hi : Thin H B i
    · exact h ⟨i,hi⟩
    obtain ⟨x,px,hx,nx⟩ := meets i
    have pos : 0 < finrank K (H.toSubmodule ⊓ (B i).toSubmodule : Submodule K _) :=
      finrank_pos_iff_exists_ne_zero.mpr ⟨⟨x,hx,px⟩,fun h => nx (congrArg Subtype.val h)⟩
    exact determinant_large U (stationary (B i)) (lt_of_le_of_ne pos (Ne.symm hi))

def allKernelEquiv (dim : 0 < Fintype.card α + Fintype.card β)
    (meets : ∀ i, Meets H.toSubmodule (B i).toSubmodule) :
    Vertical H B ≃ LinearMap.ker (intersectionMap H.toSubmodule (underlying (selected H B))) :=
  (discard H B meets).trans (kernelEquiv H (selected H B) dim (fun i => i.property))

variable [Fintype ι] {a : ι → ℕ} {k m : ℕ}

include dim meets in
theorem active_weight
    (ambient : finrank K (((α → K) × (β → K))) = k + m)
    (sol : finrank K H.toSubmodule = k)
    (rank : ∀ i, finrank K (B i).toSubmodule + a i = m + 1)
    (rigid : Subsingleton (Vertical H B)) :
    k*m ≤ ∑ i : {i // Thin H B i}, a i.val := by
  have sub : Subsingleton (Vertical H (selected H B)) :=
    (discard H B meets).symm.injective.subsingleton
  have inj := (rigid_iff H (selected H B) dim (fun i => i.property)).mp sub
  have count := LinearMap.finrank_le_finrank_of_injective inj
  have hq : finrank K (((α → K) × (β → K)) ⧸ H.toSubmodule) = m := by
    have := H.toSubmodule.finrank_quotient_add_finrank
    omega
  let Q := underlying (selected H B)
  have line (i) : finrank K (H.toSubmodule ⊓ Q i : Submodule K _) = 1 := i.property
  have side (i) : finrank K (((α → K) × (β → K)) ⧸ (H.toSubmodule ⊔ Q i : Submodule K _)) =
      a i.val := by
    have := H.toSubmodule.finrank_sup_add_finrank_inf_eq (Q i)
    have := (H.toSubmodule ⊔ Q i : Submodule K _).finrank_quotient_add_finrank
    have := line i
    have h : finrank K (Q i) + a i.val = m+1 := rank i.val
    omega
  change finrank K (Velocity H.toSubmodule) ≤
    finrank K (∀ i, (H.toSubmodule ⊓ Q i : Submodule K _) →ₗ[K]
      ((α → K) × (β → K)) ⧸ (H.toSubmodule ⊔ Q i : Submodule K _)) at count
  simpa only [Velocity,finrank_pi_fintype,finrank_linearMap,line,one_mul,side,sol,hq] using count

include dim meets in
theorem rigid_lines
    (ambient : finrank K (((α → K) × (β → K))) = k + m)
    (sol : finrank K H.toSubmodule = k)
    (rank : ∀ i, finrank K (B i).toSubmodule + a i = m + 1)
    (pos : ∀ i, 0 < a i) (total : ∑ i, a i = k*m)
    (rigid : Subsingleton (Vertical H B)) (i : ι) : Thin H B i := by
  have count := active_weight H B dim meets ambient sol rank rigid
  by_contra hi
  have sum := Fintype.sum_subtype_add_sum_subtype (Thin H B) a
  rw [total] at sum
  have strict : 0 < ∑ i : {i // ¬ Thin H B i}, a i.val :=
    Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨⟨i,hi⟩,Finset.mem_univ _,pos i⟩
  omega

end Schubert.FirstOrder
