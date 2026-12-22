module

public import Schubert.UnframedBranchGauge

@[expose] public section

/-!
# Transferring the transverse determinant line to normalized coordinates

The left kernel of the augmented system is defined by a tensor relation
on marked vectors together with the annihilator of each lower column span.
A change of input bases rescales the individual summands of the relation.
Thus its dimension and full support survive the normalization.
-/

noncomputable section
namespace Schubert.BranchChart
open FrameMap Intrinsic Matrix Module Augmented Framed MvPolynomial

variable {k K E α β ι : Type*} [Field k] [Field K] [Algebra k K] [Field E]
  [Fintype β] {a : ι → ℕ}

variable {z w : SFrame K α β a} {p : ι → α} {q : Pivots β a}


theorem Gauge.kernel_eq (g : Gauge z w p q) (i : ι) (x : β → K) :
    equations z i x = 0 ↔ equations w i x = 0 := by
  have unit : IsUnit (block z q i)ᵀ.det := by rw [det_transpose]; exact g.det i
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr unit)
  rw [equations,equations,g.tail_eq i,transpose_mul,mulVecLin_apply,mulVecLin_apply,
    ← mulVec_mulVec]
  exact ⟨fun he => inj (he.trans (mulVec_zero _).symm),fun he => by rw [he,mulVec_zero]⟩

variable [Fintype ι]

theorem Gauge.spanning (g : Gauge z w p q)
    (h : LinearMap.range (Stacked.marks z.2.1 Finset.univ) = ⊤) :
    LinearMap.range (Stacked.marks w.2.1 Finset.univ) = ⊤ := by
  rw [Stacked.marks,Fintype.range_linearCombination] at h ⊢
  apply top_unique
  rw [← h]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change z.2.1 i ∈ _
  rw [g.mark_eq i]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

variable [DecidableEq ι] [DecidableEq β] {e : (ι × β) ≃ Out α β ι a}

def scaleRows (z : SFrame K α β a) (p : ι → α) (y : ι × β → K) : ι × β → K :=
  fun j => z.2.1 j.1 (p j.1) * y j

theorem Gauge.left (g : Gauge z w p q) (e : (ι × β) ≃ Out α β ι a) (y : ι × β → K) :
    scaleRows z p y ᵥ* matrix e w.2.1 (equations w) = 0 ↔
      y ᵥ* matrix e z.2.1 (equations z) = 0 := by
  have before := left_iff e z.2.1 (equations z) (fun i r => y (i,r))
  have after := left_iff e w.2.1 (equations w) (fun i r => scaleRows z p y (i,r))
  change y ᵥ* _ = 0 ↔ _ at before
  change scaleRows z p y ᵥ* _ = 0 ↔ _ at after
  rw [before,after]
  apply and_congr
  · apply forall_congr'
    intro r
    apply iff_of_eq
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [g.mark_eq i,smul_smul,mul_comm]
    rfl
  · apply forall_congr'
    intro i
    change equations w i (z.2.1 i (p i) • (fun r => y (i,r))) = 0 ↔ _
    rw [g.kernel_eq i,map_smul,smul_eq_zero,or_iff_right (g.scale i)]

theorem left_line {J : Type*} [Fintype J] (M : Matrix J J K)
    (one : finrank K (LinearMap.ker M.mulVecLin) = 1)
    (y : J → K) (hy : y ≠ 0) (hl : y ᵥ* M = 0) (x : J → K) (hx : x ᵥ* M = 0) :
    ∃ c : K, c • y = x := by
  have h := M.mulVecLin.finrank_range_add_finrank_ker
  have ht := Mᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,one] at h
  rw [finrank_range_mulVecLin,rank_transpose] at ht
  have h1 := Nat.add_left_cancel (ht.trans h.symm)
  have hmem : y ∈ LinearMap.ker Mᵀ.mulVecLin := by
    rw [LinearMap.mem_ker,mulVecLin_apply,mulVec_transpose,hl]
  apply Submodule.mem_span_singleton.mp
  rw [← eq_span_singleton_of_mem_of_finrank_eq_one h1 hmem hy,
    LinearMap.mem_ker,mulVecLin_apply,mulVec_transpose,hx]

theorem Gauge.kernel_one (g : Gauge z w p q) (e : (ι × β) ≃ Out α β ι a)
    (one : finrank K (LinearMap.ker (matrix e z.2.1 (equations z)).mulVecLin) = 1)
    (y : ι × β → K) (hy : y ≠ 0) (hl : y ᵥ* matrix e z.2.1 (equations z) = 0) :
    finrank K (LinearMap.ker (matrix e w.2.1 (equations w)).mulVecLin) = 1 := by
  apply KernelTransfer.nullity_one_of_left _ (scaleRows z p y) _ ((g.left e y).mpr hl)
  · intro x hx
    let x' : ι × β → K := fun j => (z.2.1 j.1 (p j.1))⁻¹ * x j
    have eq : scaleRows z p x' = x := funext fun j => mul_inv_cancel_left₀ (g.scale j.1) (x j)
    rw [← eq,g.left e] at hx
    obtain ⟨t,rfl'⟩ := left_line _ one y hy hl x' hx
    refine ⟨t,?_⟩
    conv_rhs => rw [← eq, ← rfl']
    funext j
    exact mul_left_comm _ _ _
  · intro he
    apply hy
    funext j
    exact (mul_eq_zero.mp (congrFun he j)).resolve_left (g.scale _)


variable [Fintype α] [DecidableEq α] [CharZero K]
  [DecidableEq (Extra α β a)]

/-- A nonpivot slot of the normalized tail detects the determinant, so it
can be recovered rationally from the other normalized coordinates. -/
theorem Gauge.transverse (g : Gauge z w p q) (h : Survives k e z) :
    ∃ (i : ι) (j : Tails β a i) (r : β), (∀ l, r ≠ q i l) ∧
      ∃ c : K, c ≠ 0 ∧ ∀ t : K,
        let b : SrcIdx α β a := .inl (.inr (⟨i,j⟩,r))
        aeval (Function.update (entries w) b (entries w b + t))
          (jacobian k (Extra α β a) e) = t * c := by
  classical
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hp := h.prime
  have hc := h.critical
  rw [as_coords] at hp hc
  obtain ⟨_,one,spans,u,ne,live,rel,coeff⟩ :=
    Augmented.divisor_theorem e hp h.fiber h.pos h.rows hc
  let y := fun j : ι × β => u j.1 j.2
  have ny : y ≠ 0 := fun eq => ne (funext fun i => funext fun r => congrFun eq (i,r))
  have hl := (left_iff e z.2.1 (equations z) u).mpr ⟨rel,coeff⟩
  have norm := g.toCanonical.slice
  have hleft := (g.left e y).mpr hl
  let v := fun (i : ι) (r : β) => scaleRows z p y (i,r)
  have hactive (i : ι) : v i ≠ 0 :=
    smul_ne_zero (g.scale i) (live i)
  have annih := ((left_iff e w.2.1 (equations w) v).mp hleft).2
  obtain ⟨i,j,r,hr,c,hc',line⟩ :=
    transverse_line_with e w.2.1 (equations w) (fun i r => ∀ l, r ≠ q i l)
      (g.spanning spans) (scaleRows z p y)
      (fun i => Slice.nonpivot norm i (v i) (hactive i) (annih i)) hleft
      (g.kernel_one e one y ny hl)
  refine ⟨i,j,r,hr,c,hc',fun t => ?_⟩
  dsimp only
  rw [as_coords,Derivative.update_eq_line]
  exact (aeval_jacobian_line k e w.2.1 (equations w) (extras w) i j r t).trans (line t)

end Schubert.BranchChart
