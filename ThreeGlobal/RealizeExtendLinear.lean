module

public import ThreeGlobal.RealizeSplitBasis

/-!
# Constant linear maps after extension to the geometric field
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open Module Submodule ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge

variable {K L F : Type} [Field K] [Field L] [Field F] [Algebra K L]
  {n m d : ℕ}

def overMap (L : Type) [Field L] [Algebra K L] (z : Vector K n →ₗ[K] Vector K d) :
    Vector L n →ₗ[L] Vector L d :=
  LinearMap.pi (fun i => formOver (algebraMap K L) ((LinearMap.proj i).comp z))

theorem overMap_apply (z : Vector K n →ₗ[K] Vector K d) (x : Vector L n) (i : Fin d) :
    overMap L z x i = ∑ j, algebraMap K L (z (Pi.single j 1) i) * x j :=
  formOver_apply _ _ _

theorem overMap_const (z : Vector K n →ₗ[K] Vector K d) (x : Vector K n) :
    overMap L z (algebraMap K L ∘ x) = algebraMap K L ∘ z x :=
  funext fun _ => formOver_comp _ _ _

theorem const_single (K L : Type) [Field K] [Field L] [Algebra K L] (j : Fin n) :
    algebraMap K L ∘ (Pi.single j 1 : Vector K n) = Pi.single j 1 := by
  funext i
  simp [Pi.single_apply,apply_ite]

theorem expansion (x : Vector L n) : ∑ i, x i • Pi.single i (1 : L) = x := by
  simpa only [← Pi.single_smul,smul_eq_mul,mul_one] using
    (show ∑ i, Pi.single i (x i) = x from Finset.univ_sum_single x)

theorem overMap_inv {f : Vector K n →ₗ[K] Vector K d} {g : Vector K d →ₗ[K] Vector K n}
    (eq : g.comp f = LinearMap.id) : (overMap L g).comp (overMap L f) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  rw [← expansion x,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,LinearMap.comp_apply,← const_single K L,overMap_const,overMap_const,
    ← LinearMap.comp_apply,eq,LinearMap.id_apply,LinearMap.id_apply]

theorem overMap_injective {z : Vector K n →ₗ[K] Vector K d} (inj : Function.Injective z) :
    Function.Injective (overMap L z) := by
  obtain ⟨b,hb⟩ := z.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have h := overMap_inv (L := L) hb
  exact Function.LeftInverse.injective (g := overMap L b) (fun x => DFunLike.congr_fun h x)

def overEquiv (L : Type) [Field L] [Algebra K L] (g : Vector K d ≃ₗ[K] Vector K d) :
    Vector L d ≃ₗ[L] Vector L d :=
  LinearEquiv.ofLinearMap (overMap L g.toLinearMap) (overMap L g.symm.toLinearMap)
    (overMap_inv (LinearMap.ext g.apply_symm_apply))
    (overMap_inv (LinearMap.ext g.symm_apply_apply))

theorem rational_over (g : Vector K d →ₗ[K] Vector K d) : RationalMatrix K (overMap L g) := by
  intro D v hv i
  rw [overMap_apply]
  exact D.sum_mem fun j _ => D.mul_mem (D.algebraMap_mem _) (hv j)

theorem basis_over (g : Vector K d ≃ₗ[K] Vector K d) : RationalBasis K (overEquiv L g) :=
  ⟨rational_over _,rational_over _⟩

theorem fixed_over [Algebra K F] [Algebra F L] [IsScalarTower K F L]
    (z : Vector K n →ₗ[K] Vector K d) : FixedMatrix F (overMap L z) := by
  intro τ v
  funext i
  rw [Function.comp_apply,overMap_apply,overMap_apply,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul]
  exact congrArg (fun y => y * τ (v j)) ((τ.restrictScalars K).commutes _)

theorem planeOver_dim (A : Submodule K (Vector K d)) :
    finrank L ↥(planeOver (algebraMap K L) A) = finrank K A :=
  fieldImage_finrank (Algebra.ofId K L) A

theorem overMap_range {z : Vector K n →ₗ[K] Vector K d} (inj : Function.Injective z) :
    (overMap L z).range = planeOver (algebraMap K L) z.range := by
  symm
  apply eq_of_le_of_finrank_eq
  · apply span_le.mpr
    rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
    exact ⟨_,overMap_const z v⟩
  rw [planeOver_dim,LinearMap.range_eq_map,LinearMap.range_eq_map,map_dim inj,
    map_dim (overMap_injective inj)]
  simp

end ThreePlane.Exchange.Realize
