module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

@[expose] public section

/-!
# Rank charts for the active marks

Choose an invertible r-by-r minor and adapt the domain and codomain
splittings to it. Fixing the three blocks A, B, C forces the fourth block
D for rank at most r. This is the linear algebra of the rank stratum.
A statement about codimension in the incidence variety requires more.
-/

open Module
namespace Schubert.RankChart

variable {𝕜 R S T : Type*} [Field 𝕜]
  [AddCommGroup R] [Module 𝕜 R]
  [AddCommGroup S] [Module 𝕜 S]
  [AddCommGroup T] [Module 𝕜 T]

/-- The chosen square minor is the invertible map A. -/
def block (A : R ≃ₗ[𝕜] R) (B : S →ₗ[𝕜] R) (C : R →ₗ[𝕜] T) (D : S →ₗ[𝕜] T) :
    (R × S) →ₗ[𝕜] (R × T) :=
  (A.toLinearMap.prod C).coprod (B.prod D)

@[simp] theorem block_apply (A : R ≃ₗ[𝕜] R) (B : S →ₗ[𝕜] R)
    (C : R →ₗ[𝕜] T) (D : S →ₗ[𝕜] T) (x : R) (y : S) :
    block A B C D (x,y) = (A x + B y, C x + D y) := rfl

variable [FiniteDimensional 𝕜 R] [FiniteDimensional 𝕜 S]

/-- On this chart the low-rank equations are exactly the entries of
D − C A⁻¹ B. In the active-mark calculation dim R = r, dim S = p − r,
and dim T = k − r. -/
theorem rank_le_iff (A : R ≃ₗ[𝕜] R) (B : S →ₗ[𝕜] R)
    (C : R →ₗ[𝕜] T) (D : S →ₗ[𝕜] T) :
    finrank 𝕜 (LinearMap.range (block A B C D)) ≤ finrank 𝕜 R ↔
      D = C.comp (A.symm.toLinearMap.comp B) := by
  let F := A.toLinearMap.prod C
  have hi : Function.Injective F := by
    intro x y h
    exact A.injective (congrArg Prod.fst h)
  have hd : finrank 𝕜 (LinearMap.range F) = finrank 𝕜 R :=
    (LinearEquiv.ofInjective F hi).finrank_eq.symm
  constructor
  · intro h
    have hle : LinearMap.range F ≤ LinearMap.range (block A B C D) := by
      rintro _ ⟨x,rfl⟩
      exact ⟨(x,0), by simp [F]⟩
    have eq := Submodule.eq_of_le_of_finrank_eq hle
      (le_antisymm (Submodule.finrank_mono hle) (h.trans_eq hd.symm))
    apply LinearMap.ext
    intro y
    have hm : (B y,D y) ∈ LinearMap.range F := by
      rw [eq]
      exact ⟨(0,y), by simp⟩
    obtain ⟨x,hx⟩ := hm
    have hx₁ : A x = B y := congrArg Prod.fst hx
    have hx₂ : C x = D y := congrArg Prod.snd hx
    change D y = C (A.symm (B y))
    rw [← hx₁, A.symm_apply_apply, hx₂]
  · rintro rfl
    rw [← hd]
    apply Submodule.finrank_mono
    rintro _ ⟨⟨x,y⟩,rfl⟩
    refine ⟨x + A.symm (B y), ?_⟩
    simp [F]

/-- The set of points in the rank chart is parametrized bijectively by
the first three blocks. This equivalence carries no structure of varieties. -/
def chartEquiv :
    {p : (R ≃ₗ[𝕜] R) × (S →ₗ[𝕜] R) × (R →ₗ[𝕜] T) × (S →ₗ[𝕜] T) //
      finrank 𝕜 (LinearMap.range (block p.1 p.2.1 p.2.2.1 p.2.2.2)) ≤ finrank 𝕜 R} ≃
    (R ≃ₗ[𝕜] R) × (S →ₗ[𝕜] R) × (R →ₗ[𝕜] T) where
  toFun p := ⟨p.val.1, p.val.2.1, p.val.2.2.1⟩
  invFun p := ⟨(p.1, p.2.1, p.2.2, p.2.2.comp (p.1.symm.toLinearMap.comp p.2.1)),
    (rank_le_iff _ _ _ _).mpr rfl⟩
  left_inv := by
    rintro ⟨⟨A,B,C,D⟩,h⟩
    have hd := (rank_le_iff A B C D).mp h
    subst D
    rfl
  right_inv := fun _ => rfl

/-- The dimension of the eliminated block, expressed in the dimensions
of the full rectangular matrix and the chosen minor. -/
theorem eliminated_dimension (𝕜 R S T : Type*) [Field 𝕜]
    [AddCommGroup R] [Module 𝕜 R] [FiniteDimensional 𝕜 R]
    [AddCommGroup S] [Module 𝕜 S] [FiniteDimensional 𝕜 S]
    [AddCommGroup T] [Module 𝕜 T] [FiniteDimensional 𝕜 T]
    (k p : ℕ) (hk : finrank 𝕜 R + finrank 𝕜 T = k)
    (hp : finrank 𝕜 R + finrank 𝕜 S = p) :
    finrank 𝕜 (S →ₗ[𝕜] T) = (k - finrank 𝕜 R) * (p - finrank 𝕜 R) := by
  rw [Module.finrank_linearMap, ← hk, ← hp, Nat.add_sub_cancel_left,
    Nat.add_sub_cancel_left, mul_comm]

end Schubert.RankChart
