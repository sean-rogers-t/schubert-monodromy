module

public import Schubert.Pullback
public import Schubert.FiniteTarget

@[expose] public section

/-! # A surviving ramification component in the moving-frame source -/

noncomputable section
namespace Schubert.FrameMap
open Module Matrix MvPolynomial Framed Derivative Augmented

variable {k K E α β ι : Type*} [Field k] [Field K] [Field E] [Algebra k K]
  [Fintype α] [Fintype β] [Fintype ι] [DecidableEq β] [DecidableEq ι]
  {a : ι → ℕ}

def equations (z : SFrame K α β a) : Equations K ι β a :=
  fun i => (z.2.2.2 i)ᵀ.mulVecLin

omit [Fintype α] [Fintype ι] [DecidableEq ι] in
theorem coeffs (z : SFrame K α β a) (i r j) :
    z.2.2.2 i r j = equations z i (Pi.single r 1) j := by
  rw [equations,mulVecLin_apply,mulVec_single_one]
  rfl

omit [Fintype α] [Fintype ι] [DecidableEq ι] in
theorem as_coords (z : SFrame K α β a) :
    entries z = coordinates z.2.1 (equations z) (extras z) := by
  funext j
  rcases j with ((⟨_,_⟩ | ⟨⟨i,h⟩,r⟩) | _)
  · rfl
  · exact coeffs z i r h
  · rfl

/-- The two finiteness conditions concern the unmarked planes over the
divisor field and the moving-frame fiber over its algebraic closure. -/
structure Survives (k : Type*) [Field k] [Algebra k K]
    (e : (ι × β) ≃ Out α β ι a) (z : SFrame K α β a) : Prop where
  pos : ∀ i, 0 < a i
  sizes : ∀ i, a i ≤ Fintype.card β
  total : ∑ i, a i = Fintype.card α * Fintype.card β
  marks : ∀ i, z.2.1 i ≠ 0
  rows : ∀ i, Function.Surjective (equations z i)
  prime : GenericDivisor k (entries z)
  critical : aeval (entries z) (jacobian k (Extra α β a) e) = 0
  planes : Finite (Solutions (Fintype.card α)
    (fun i => LinearMap.range (FrameInputs.frame (forget z) i)))
  geometric : Finite {w : SFrame (AlgebraicClosure K) α β a //
    forget w = mapTarget (AlgebraicClosure K) (forget z)}

variable {e : (ι × β) ≃ Out α β ι a} {z : SFrame K α β a}

theorem Survives.fiber (h : Survives k e z) :
    FiberData (ChartInputs.inc z.1.1.mulVecLin)
      (ChartInputs.inputs z.2.1 (equations z) z.1.1.mulVecLin (fun i => (z.2.2.1 i).mulVecLin))
      a z.2.1 (Fintype.card β) := by
  apply ChartInputs.raw_fiber _ _ h.marks (ChartInputs.T_injective_of_surj h.rows) h.sizes h.total
  rw [funext (FrameInputs.inputs_eq z.2.1 (equations z) z.1.1 z.1.2 z.2.2.1 z.2.2.2 (coeffs z))]
  exact h.planes

variable [CharZero K] [DecidableEq α]

theorem Survives.unique_prime (h : Survives k e z) :
    RingHom.ker (aeval (entries z) :
      MvPolynomial (SrcIdx α β a) k →ₐ[k] K).toRingHom =
    RingHom.ker (aeval (Param.point k α β (Extra α β a) a) :
      MvPolynomial (SrcIdx α β a) k →ₐ[k] Param.RingP k α β ι (Extra α β a) a).toRingHom := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hp := h.prime
  have hc := h.critical
  rw [as_coords] at hp hc ⊢
  exact Param.unique_prime e hp h.fiber h.pos h.rows hc

set_option maxHeartbeats 800000 in
theorem Survives.local_data (h : Survives k e z) :
    (∃ f : MvPolynomial (SrcIdx α β a) k, (∀ p : MvPolynomial (SrcIdx α β a) k,
      aeval (entries z) p = 0 ↔ f ∣ p) ∧ f ∣ jacobian k (Extra α β a) e ∧
      ¬ f ^ 2 ∣ jacobian k (Extra α β a) e) ∧
    (∃ l : SrcIdx α β a, AlgebraicIndependent k (fun j : {j // j ≠ l} => entries z j) ∧
      IntermediateField.adjoin k (Set.range (fun j : {j // j ≠ l} => entries z j)) = ⊤) ∧
    finrank K (LinearMap.ker (matrix e z.2.1 (equations z)).mulVecLin) = 1 ∧
    LinearMap.range (Stacked.marks z.2.1 Finset.univ) = ⊤ ∧
    ∃ y : ι × β → K, y ≠ 0 ∧ (∀ i, (fun r => y (i,r)) ≠ 0) ∧
      y ᵥ* raw e z.2.1 z.2.2.2 = 0 := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hp := h.prime
  have hc := h.critical
  rw [as_coords] at hp hc ⊢
  obtain ⟨simple,one,spans,u,ne,live,rel,coeff⟩ := divisor_theorem e hp h.fiber h.pos h.rows hc
  let y := fun j : ι × β => u j.1 j.2
  have left := (left_iff e z.2.1 (equations z) u).mpr ⟨rel,coeff⟩
  obtain ⟨i,hj,r,c,hc',line⟩ := transverse_line e z.2.1 (equations z) spans y live left one
  let l : SrcIdx α β a := .inl (.inr (⟨i,hj⟩,r))
  let : DecidableEq (Extra α β a) := Classical.typeDecidableEq _
  have test (t : K) : aeval (Function.update (coordinates z.2.1 (equations z) (extras z))
      l (coordinates z.2.1 (equations z) (extras z) l + t))
      (jacobian k (Extra α β a) e) = t*c := by
    rw [update_eq_line]
    exact (aeval_jacobian_line k e z.2.1 (equations z) (extras z) i hj r t).trans (line t)
  refine ⟨simple,⟨l,(hp.simple_rational _ l c hc' test).2⟩,one,spans,y,?_,live,?_⟩
  · exact fun eq => ne (funext fun i => funext fun r => congrFun eq (i,r))
  · have hb : z.2.2.2 = FrameInputs.rows (equations z) :=
      funext fun i => Matrix.ext fun r j => coeffs z i r j
    rw [hb]
    exact (congrArg (fun M => y ᵥ* M) (raw_field e z.2.1 (equations z))).trans left

theorem Survives.ramified (h : Survives k e z) : ¬ Function.Surjective (differential z) := by
  obtain ⟨_,_,_,_,y,ne,_,hl⟩ := h.local_data
  exact FrameMap.ramified e z y ne hl

/-- No tangent or rank hypothesis is made on the competing lift beyond
ramification. The field extension may be arbitrary. -/
theorem Survives.unique_ramified [Algebra K E] (h : Survives k e z) (w : SFrame E α β a)
    (same : forget w = mapTarget E (forget z)) (ram : ¬ Function.Surjective (differential w)) :
    w = mapSource E z := by
  have alg := algebraic_of_finite_fiber z h.prime h.geometric
  obtain ⟨_,_,_,spans,y,_,live,hl⟩ := h.local_data
  apply unique_extended e z w (same.trans (map_forget E z).symm)
    (common_tangent e z w h.prime alg same ram) spans y live hl
  intro i
  have hi := ChartInputs.T_injective_of_surj h.rows i
  rw [FrameInputs.T_eq _ _ (coeffs z) i] at hi
  exact hi

end Schubert.FrameMap
