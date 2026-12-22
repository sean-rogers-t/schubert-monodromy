module

public import Schubert.SourceTangent
public import Schubert.Extend
public import Schubert.FrameBase
public import Schubert.BaseRecovery
public import Schubert.RawInputs

@[expose] public section

/-!
# Common tangent at all geometric ramified lifts in the moving frame chart

The first lift is the generic point of a divisor, algebraic over its image.
The competing lift lies over an arbitrary extension, with no genericity or
rank assumptions except that its differential is not surjective.
-/

noncomputable section
namespace Schubert.FrameMap
open Module Matrix Framed Derivative Augmented

variable {k K E α β ι : Type*} [Field k] [Field K] [Field E] [Algebra k K] [CharZero K]
    [Algebra K E] [Fintype α] [Fintype β] [Fintype ι]
    [DecidableEq β] [DecidableEq ι] {a : ι → ℕ}

omit [DecidableEq β] [DecidableEq ι] in
theorem common_tangent (e : (ι × β) ≃ Out α β ι a)
    (z : SFrame K α β a) (w : SFrame E α β a)
    (prime : GenericDivisor k (entries z))
    (alg : Algebra.IsAlgebraic (IntermediateField.adjoin k (targetEntries (forget z))) K)
    (same : forget w = mapTarget E (forget z))
    (ram : ¬ Function.Surjective (differential w)) :
    LinearMap.range (differential w) ≤ LinearMap.range (differential (mapSource E z)) := by
  let : Algebra k E := ((algebraMap K E).comp (algebraMap k K)).toAlgebra
  let : IsScalarTower k K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨L,inj,along⟩ := transverse z prime alg
  have dim := (sourceChange e z).finrank_eq.trans (targetChange z).finrank_eq.symm
  apply Branch.hyperplane (differential z) L dim inj (targetLinear E)
    (target_span (K := K) E α β _) _ _ (fun h => ram (LinearMap.range_eq_top.mp h))
  intro x hx
  constructor
  · obtain ⟨D,rfl⟩ := along x hx
    obtain ⟨D',ext⟩ := Derivative.extend (E := E) D
    refine ⟨differentiate D' w, ?_⟩
    rw [differentiate_forget, same, map_derive D D' ext, differentiate_forget]
    rfl
  · exact ⟨mapSource E x,map_differential E z x⟩

omit [CharZero K] in
/-- The test for a ramified lift here is failure of surjectivity of the
actual frame differential. This follows from any nonzero left relation. -/
theorem ramified (e : (ι × β) ≃ Out α β ι a)
    (z : SFrame K α β a) (y : ι × β → K) (ne : y ≠ 0)
    (hl : y ᵥ* raw e z.2.1 z.2.2.2 = 0) :
    ¬ Function.Surjective (differential z) := by
  intro onto
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  obtain ⟨x,hx⟩ := onto ((targetChange z).symm (Pi.single j 1,0))
  have h := differential_block e z (sourceChange e z x)
  rw [LinearEquiv.symm_apply_apply, ← differential_apply, hx, LinearEquiv.apply_symm_apply] at h
  have zero : y ⬝ᵥ (Pi.single j 1) = 0 := by
    rw [show Pi.single j 1 = _ from congrArg Prod.fst h, dotProduct_mulVec,hl,zero_dotProduct]
  exact hj (by simpa only [Pi.zero_apply, dotProduct_single, mul_one] using zero)

omit [DecidableEq ι] [DecidableEq β] in
/-- At a ramified generic point every image velocity is realized by
a derivation of the source field. This does not prescribe the source
velocity, which may be changed by a vector in the differential kernel. -/
theorem image_velocity (e : (ι × β) ≃ Out α β ι a)
    (z : SFrame K α β a) (prime : GenericDivisor k (entries z))
    (alg : Algebra.IsAlgebraic (IntermediateField.adjoin k (targetEntries (forget z))) K)
    (ram : ¬ Function.Surjective (differential z)) (x : SFrame K α β a) :
    ∃ D : Derivation k K K, differential z x = differentiateTarget D (forget z) := by
  obtain ⟨L,inj,along⟩ := transverse z prime alg
  have dim := (sourceChange e z).finrank_eq.trans (targetChange z).finrank_eq.symm
  have ni : ¬ Function.Injective (differential z) :=
    fun h => ram ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp h)
  rw [injective_iff_map_eq_zero] at ni
  push Not at ni
  obtain ⟨v,hv,ne⟩ := ni
  have nv : L v ≠ 0 := fun h => ne (inj v h hv)
  obtain ⟨D,hd⟩ := along (x - (L x / L v) • v) (by
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ nv, sub_self])
  refine ⟨D, ?_⟩
  rw [← differentiate_forget, hd, map_sub, map_smul, hv, smul_zero, sub_zero]

end Schubert.FrameMap
