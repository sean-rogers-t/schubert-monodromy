module

public import Schubert.TargetTest
public import Schubert.Differential
public import Schubert.Stacked

@[expose] public section

/-!
# Recovery from the actual target tangent space in frames

Work at two lifts over the same input frames. Test only displacements
of the lower rows induced by ambient rank-one maps. The first lift
needs no corank hypothesis. If its differential image lies in that
of a second lift having a fully supported relation and spanning marks,
their graph matrices agree.
-/

noncomputable section
namespace Schubert.FrameMap
open Matrix Augmented

variable {K α β ι : Type*} [Field K] [Fintype α] [Fintype β] [Fintype ι]
    [DecidableEq ι] [DecidableEq β] {a : ι → ℕ}

omit [Fintype ι] [Fintype β] [DecidableEq β] [DecidableEq ι] in
theorem test_lifts {d : ι → ℕ} (z : Source K α β d)
    (φ : ((α → K) × (β → K)) →ₗ[K] K)
    (hφ : ∀ x, φ (x,z.1.1 *ᵥ x) = 0) (b : ι → β → K) :
    displace (forget z) φ b ∈ LinearMap.range (differential z) := by
  let f := displace (forget z) φ b
  refine ⟨(S z).symm (0,(T z f).2), (T z).injective ?_⟩
  rw [differential_apply,block_form]
  refine Prod.ext ?_ rfl
  funext i
  rw [displace_test]
  change (0 : Matrix β α K) *ᵥ z.2.1 i + z.2.2.2 i *ᵥ 0 =
    φ (z.2.1 i,z.1.1 *ᵥ z.2.1 i) • b i
  rw [hφ, zero_smul, zero_mulVec, mulVec_zero, add_zero]

/-- An active left relation detects the value of the functional
on every marked vector. -/
theorem test_detects (e : (ι × β) ≃ Out α β ι a)
    (z : Source K α β (fun i => Fintype.card β - a i))
    (y : ι × β → K) (live : ∀ i, (fun r => y (i,r)) ≠ 0)
    (hl : y ᵥ* raw e z.2.1 z.2.2.2 = 0)
    (φ : ((α → K) × (β → K)) →ₗ[K] K)
    (tangent : ∀ b, displace (forget z) φ b ∈ LinearMap.range (differential z))
    (i : ι) : φ (z.2.1 i, z.1.1 *ᵥ z.2.1 i) = 0 := by
  obtain ⟨r,hyr⟩ := Function.ne_iff.mp (live i)
  change y (i,r) ≠ 0 at hyr
  let b := fun l s => (Pi.single (i,r) (1 : K) : ι × β → K) (l,s)
  obtain ⟨dz,hd⟩ := tangent b
  have h := differential_block e z (sourceChange e z dz)
  rw [LinearEquiv.symm_apply_apply, ← differential_apply, hd] at h
  have hz : y ⬝ᵥ (targetChange z (displace (forget z) φ b)).1 = 0 := by
    rw [h, dotProduct_mulVec, hl,zero_dotProduct]
  change ∑ j : ι × β, y j * (T z (displace (forget z) φ b)).1 j.1 j.2 = 0 at hz
  rw [Finset.sum_eq_single (i,r)] at hz
  · rw [displace_test, Pi.smul_apply, smul_eq_mul] at hz
    have he : b i r = 1 := Pi.single_eq_same _ _
    rw [he, mul_one] at hz
    exact (mul_eq_zero.mp hz).resolve_left hyr
  · intro j _ hji
    rw [displace_test, Pi.smul_apply, smul_eq_mul]
    have he : b j.1 j.2 = 0 := Pi.single_eq_of_ne hji _
    rw [he,mul_zero,mul_zero]
  · simp

/-- Equality of tangent images is more than what is needed. The same
target frames and one inclusion suffice to recover the solution. -/
theorem unique_graph (e : (ι × β) ≃ Out α β ι a)
    (w z : Source K α β (fun i => Fintype.card β - a i))
    (same : forget w = forget z)
    (tangent : LinearMap.range (differential w) ≤ LinearMap.range (differential z))
    (spans : LinearMap.range (Stacked.marks z.2.1 Finset.univ) = ⊤)
    (y : ι × β → K) (live : ∀ i, (fun r => y (i,r)) ≠ 0)
    (hl : y ᵥ* raw e z.2.1 z.2.2.2 = 0) :
    w.1.1 = z.1.1 := by
  have h (r : β) (i : ι) : (z.1.1 *ᵥ z.2.1 i) r - (w.1.1 *ᵥ z.2.1 i) r = 0 := by
    let φ := (LinearMap.proj r).comp (ChartInputs.project w.1.1.mulVecLin)
    apply test_detects e z y live hl φ _ i
    intro b
    rw [← same]
    exact tangent (test_lifts w φ (fun x => sub_self _) b)
  have he : z.1.1.mulVecLin = w.1.1.mulVecLin := by
    apply LinearMap.ext
    intro x
    obtain ⟨d,rfl⟩ := LinearMap.range_eq_top.mp spans x
    rw [Stacked.marks,Fintype.linearCombination_apply,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,map_smul]
    exact congrArg (d i • ·) (funext fun r => sub_eq_zero.mp (h r i))
  exact (Matrix.mulVecLin_injective he).symm

end Schubert.FrameMap
