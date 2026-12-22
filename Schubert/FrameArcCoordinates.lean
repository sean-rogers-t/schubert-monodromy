module

public import Schubert.FrameArcMotion

@[expose] public section

/-!
# Free graph coordinates of every competing regular branch solution

The derivative of the input can be prescribed by a geometric shear
on a reordered frame. Injectivity at the other sheet then forces the
same shear on its graph and normalized marks. Graph coordinates are
algebraically independent and all marked coefficients are nonzero.
-/

noncomputable section
namespace Schubert.FrameArc
open FrameMap FrameInputs Intrinsic Matrix Reindex Augmented MvPolynomial

variable {k K E α β ι : Type*} [Field k] [Field K] [Field E] [Algebra k K] [Algebra K E]
    [Algebra k E] [IsScalarTower k K E]

theorem partial_at {σ : Type*} [DecidableEq σ] (y : σ → E) (D : Derivation k E E) (j : σ)
    (h : ∀ i, D (y i) = if i = j then 1 else 0) (b : MvPolynomial σ k) :
    aeval y (pderiv j b) = D (aeval y b) := by
  induction b using MvPolynomial.induction_on with
  | C c => rw [derivation_C,map_zero,aeval_C,D.map_algebraMap]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | mul_X p i hp =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,pderiv_X,map_add,map_mul,map_mul,aeval_X,hp,
      map_mul,aeval_X,D.leibniz,h,smul_eq_mul,smul_eq_mul]
    by_cases he : i = j <;> simp [he]

theorem ai_of_partial [CharZero E] {σ : Type*} [DecidableEq σ] (y : σ → E)
    (h : ∀ j, ∃ D : Derivation k E E, ∀ i, D (y i) = if i = j then 1 else 0) :
    AlgebraicIndependent k y := by
  by_contra dep
  obtain ⟨b,hb,j,hj⟩ := Derivative.target_equation y dep
  obtain ⟨D,hD⟩ := h j
  exact hj (by rw [partial_at _ D _ hD,hb,map_zero])

variable [Fintype α] [Fintype β] [Fintype ι] [DecidableEq β] [DecidableEq ι] [CharZero K]
    {a : ι → ℕ} {e : (ι × β) ≃ Out α β ι a} {z : SFrame K α β a}
    {p : Equiv.Perm (α ⊕ β)} {q : Cols (fun i => Fintype.card β - a i)} {w : SFrame E α β a}

theorem general_graph (h : Survives k e z)
    (hw : forget w = rearrange (mapTarget E (forget z)) p q)
    (inj : Function.Injective (differential w)) :
    AlgebraicIndependent k (fun j : β × α => w.1.1 j.1 j.2) := by
  classical
  let : CharZero E := Algebra.charZero_of_charZero K E
  apply ai_of_partial
  intro j
  let A : Matrix β α K := Matrix.of fun i r => if (i,r) = j then 1 else 0
  obtain ⟨D,hD⟩ := regular_motion h p q hw inj A 0
  refine ⟨D,?_⟩
  rintro ⟨i,r⟩
  have he : D (w.1.1 i r) = algebraMap K E (A i r) := congrArg (fun s => s.1.1 i r) hD
  simpa [A,apply_ite (algebraMap K E)] using he

theorem general_coeff (h : Survives k e z)
    (hw : forget w = rearrange (mapTarget E (forget z)) p q)
    (inj : Function.Injective (differential w)) (i : ι) (j : Fin (Fintype.card β - a i)) :
    w.1.2 i j ≠ 0 := by
  obtain ⟨D,hD⟩ := regular_motion h p q hw inj 0 (fun _ _ => 1)
  have he : D (w.1.2 i j) = algebraMap K E 1 := congrArg (fun s => s.1.2 i j) hD
  intro ne
  rw [ne,map_zero,map_one] at he
  exact zero_ne_one he

end Schubert.FrameArc
