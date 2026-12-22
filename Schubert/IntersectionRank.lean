module

public import Schubert.GrassField
public import Schubert.Incidence
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

@[expose] public section

/-!
# Regular competitors have line intersections

The compatibility condition on a full intersection imposes independent
conditions through the input velocities. If one intersection has dimension
larger than one, the number of conditions exceeds the dimension of the
solution velocity space.
-/

noncomputable section
namespace Schubert.Intrinsic
open Module

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  {H : Submodule K V} {P : ι → Submodule K V}

/-- Restrict a solution velocity to each intersection, modulo the sum. -/
def intersectionMap (H : Submodule K V) (P : ι → Submodule K V) :
    Velocity H →ₗ[K] (∀ i, (H ⊓ P i : Submodule K V) →ₗ[K] V ⧸ (H ⊔ P i : Submodule K V)) where
  toFun T i := (Submodule.factor (show H ≤ H ⊔ P i from le_sup_left)).comp
    (T.comp (Submodule.inclusion inf_le_left))
  map_add' T S := by
    funext i
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearMap.add_apply, Pi.add_apply, map_add]
  map_smul' c T := by
    funext i
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, map_smul,
      RingHom.id_apply]

theorem intersectionMap_surjective (reg : Regular H P) :
    Function.Surjective (intersectionMap H P) := by
  intro U
  have lift (i : ι) : ∃ A : V →ₗ[K] V, ∀ x : (H ⊓ P i : Submodule K V),
      (H ⊔ P i : Submodule K V).mkQ (A x) = U i x := by
    obtain ⟨L,hL⟩ := (H ⊔ P i : Submodule K V).mkQ_surjective.surjective_linearMapComp_left (U i)
    obtain ⟨A,hA⟩ := L.exists_extend
    refine ⟨A,fun x => ?_⟩
    exact (congrArg (H ⊔ P i : Submodule K V).mkQ (DFunLike.congr_fun hA x)).trans
      (DFunLike.congr_fun hL x)
  choose A hA using lift
  obtain ⟨T,hT⟩ := reg (fun i => (P i).mkQ.comp ((A i).comp (P i).subtype))
  refine ⟨T,funext fun i => LinearMap.ext fun x => ?_⟩
  exact (hT i x x.property.1 x.property.2).trans (hA i x)

variable [FiniteDimensional K V] [Fintype ι]

theorem regular_bound (reg : Regular H P) :
    ∑ i, finrank K (H ⊓ P i : Submodule K V) * finrank K (V ⧸ (H ⊔ P i : Submodule K V))
      ≤ finrank K H * finrank K (V ⧸ H) := by
  have count := LinearMap.finrank_le_finrank_of_surjective (intersectionMap_surjective reg)
  simpa only [finrank_pi_fintype, Velocity, finrank_linearMap] using count

/-- In the expected dimension, regularity forces every nonzero intersection to be a line. -/
theorem regular_lines {a : ι → ℕ} {k m : ℕ} (reg : Regular H P)
    (meets : ∀ i, Meets H (P i)) (ambient : finrank K V = k + m) (sol : finrank K H = k)
    (inputs : ∀ i, finrank K (P i) + a i = m + 1) (total : ∑ i, a i = k * m) (i : ι) :
    finrank K (H ⊓ P i : Submodule K V) = 1 := by
  have pos (j : ι) : 0 < finrank K (H ⊓ P j : Submodule K V) := by
    obtain ⟨x,hp,hh,hx⟩ := meets j
    exact finrank_pos_iff_exists_ne_zero.mpr ⟨⟨x,hh,hp⟩,fun h => hx (congrArg Subtype.val h)⟩
  have size (j : ι) :
      finrank K (V ⧸ (H ⊔ P j : Submodule K V)) + 1 =
        a j + finrank K (H ⊓ P j : Submodule K V) := by
    have := H.finrank_sup_add_finrank_inf_eq (P j)
    have := (H ⊔ P j : Submodule K V).finrank_quotient_add_finrank
    have := inputs j
    omega
  have bound := regular_bound reg
  have dim : finrank K (V ⧸ H) = m := by
    have := H.finrank_quotient_add_finrank
    omega
  rw [sol, dim, ← total] at bound
  by_contra ne
  apply (not_lt_of_ge bound)
  apply Finset.sum_lt_sum
  · intro j _
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (pos j))
    have := size j
    have := pos j
    omega
  · refine ⟨i, Finset.mem_univ _, lt_of_lt_of_le ?_ (Nat.le_mul_of_pos_left _ (pos i))⟩
    have := size i
    have := pos i
    omega

end Schubert.Intrinsic
