module

public import Schubert.MixedRigidity

@[expose] public section

/-! # A mixed-color fold witness

Lift the candidate graph direction into the tails. At the first mixed
mark the tail coefficient is nonzero. Choose the upper tail matrix to
send it to a separating mark and set the other upper tails to zero.
The resulting second-order vector fails exactly the omitted mixed
equation and cannot belong to the range of the entire linear map.
-/

noncomputable section
namespace Schubert.Fold
open Module Matrix Cyclic Augmented

variable {K α β ι : Type*} [Field K] [Fintype α] [Fintype β] [Fintype ι]
  {a : ι → ℕ}

omit [Fintype α] in
theorem send_vector {n : ℕ} {u : Fin n → K} (nu : u ≠ 0) (v : α → K) :
    ∃ C : Matrix α (Fin n) K, C *ᵥ u = v := by
  obtain ⟨j,nj⟩ := Function.ne_iff.mp nu
  change u j ≠ 0 at nj
  refine ⟨Matrix.of fun r s => if j = s then v r / u j else 0,?_⟩
  funext r
  simp [mulVec,dotProduct,ite_mul,div_mul_cancel₀ _ nj]

namespace Pattern
variable [DecidableEq ι] {P : Pattern K α β a} {B : Tails K β a}

theorem TailData.kernel (data : P.TailData B) :
    ∃ μ : ∀ i, Fin (Fintype.card β - a i) → K, μ P.i ≠ 0 ∧
      ∀ s, P.A *ᵥ P.v s + B s *ᵥ μ s = 0 := by
  choose t ht using fun s => LinearMap.mem_range.mp
    ((data.range s (P.A *ᵥ P.v s)).mpr fun _ mem => P.ratio_on_row mem)
  have h (s : ι) : P.A *ᵥ P.v s + B s *ᵥ (-t s) = 0 := by
    rw [mulVec_neg,← ht,mulVecLin_apply,add_neg_cancel]
  refine ⟨-t,?_,h⟩
  intro zero
  have hz := h P.i
  change -t P.i = 0 at zero
  rw [zero,mulVec_zero,add_zero] at hz
  exact P.first_ne (.inl rfl) (congrFun hz _)

theorem TailData.unique (data : P.TailData B)
    (μ : ∀ i, Fin (Fintype.card β - a i) → K)
    (hμ : ∀ s, P.A *ᵥ P.v s + B s *ᵥ μ s = 0) (y : Block K α β a)
    (hy : ∀ s, y.1 *ᵥ P.v s + B s *ᵥ y.2 s = 0) :
    ∃ c : K, y = c • (P.A,μ) := by
  obtain ⟨c,hc⟩ := data.graph y.1 y.2 (fun s b _ _ => congrFun (hy s) b) (fun s _ => hy s)
  refine ⟨c,Prod.ext hc ?_⟩
  funext s
  apply data.injective s
  change B s *ᵥ y.2 s = B s *ᵥ (c • μ s)
  rw [mulVec_smul,eq_neg_of_add_eq_zero_right (hμ s),eq_neg_of_add_eq_zero_right (hy s),
    hc,smul_mulVec,smul_neg]

theorem TailData.obstruction (data : P.TailData B)
    (μ : ∀ i, Fin (Fintype.card β - a i) → K) (ne : μ P.i ≠ 0) :
    ∃ C : ∀ i, Matrix α (Fin (Fintype.card β - a i)) K,
      ¬ ∃ y : Block K α β a, ∀ s, y.1 *ᵥ P.v s + B s *ᵥ y.2 s =
        P.A *ᵥ (C s *ᵥ μ s) := by
  obtain ⟨h,hp,hq⟩ := P.separator
  obtain ⟨U,hU⟩ := send_vector ne h
  let C : ∀ s, Matrix α (Fin (Fintype.card β - a s)) K := Pi.single P.i U
  refine ⟨C,?_⟩
  rintro ⟨y,hy⟩
  have other (s : ι) (hs : s ≠ P.i) : y.1 *ᵥ P.v s + B s *ᵥ y.2 s = 0 := by
    rw [hy,show C s = 0 from Pi.single_eq_of_ne hs _,zero_mulVec,mulVec_zero]
  have main := hy P.i
  rw [show C P.i = U from Pi.single_eq_same _ _,hU] at main
  have raw (s : ι) (b : β) (mem : s ∈ row P.color b) (le : s = P.i → b ≠ P.p) :
      (y.1 *ᵥ P.v s + B s *ᵥ y.2 s) b = 0 := by
    by_cases hs : s = P.i
    · subst s
      have nq : b ≠ P.q := fun e => P.exchange.cross_left (e ▸ mem)
      rw [main]
      change P.A b ⬝ᵥ h = 0
      rw [P.rest b (le rfl) nq,zero_dotProduct]
    · rw [other _ hs]
      rfl
  obtain ⟨c,hc⟩ := data.graph y.1 y.2 raw other
  rw [hc,smul_mulVec] at main
  have eq := congrFun main P.p
  have pivot : P.donor P.i = P.q := by simp [donor]
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,P.ratio_on_row P.exchange.left,
    data.test _ _ _ P.exchange.left,pivot,mul_left_comm,← mul_add,hp] at eq
  have nr : P.ratio P.i P.p ≠ 0 := by
    rw [ratio,ite_eq_left (Or.inl rfl)]
    exact div_ne_zero (P.first_ne (.inl rfl)) (P.donor_ne (.inl rfl))
  exact hq ((congrFun main P.q).symm.trans ((mul_eq_zero.mp eq).resolve_left nr))

end Pattern

/-- Construction for all nonboundary data over any infinite field. -/
theorem mixed_witness (K α β : Type*) [Field K] [Infinite K] [Fintype α] [Fintype β]
    (hk : 0 < Fintype.card α) (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (large : ¬ Boundary.Small (Fintype.card α) (Fintype.card β) a) :
    ∃ v B C, Witness (α:=α) (β:=β) (K:=K) a v B C := by
  classical
  obtain ⟨P⟩ := pattern_exists K α β hk pos cap total large
  obtain ⟨B,data⟩ := P.tails_exist
  obtain ⟨μ,ne,hμ⟩ := data.kernel
  obtain ⟨C,hC⟩ := data.obstruction μ ne
  refine ⟨P.v,B,C,P.marks,data.injective,(P.A,μ),?_,hμ,data.unique μ hμ,hC⟩
  exact fun e => ne (congrFun (congrArg Prod.snd e) _)

end Schubert.Fold
