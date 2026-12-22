module

public import Schubert.Projector
public import Schubert.RowsParam
public import Schubert.UniversalKernel

@[expose] public section

/-!
# A single polynomial family of supported relations

Auxiliary variables C, W, Z give a projection candidate, trial relation,
and row normalizers. They are independent variables of the parameter
ring, never extra independent entries of the ramification chart.
The raw equation rows are adjusted polynomially to annihilate the output
relation. At every spanning full-support point there is a specialization
of the parameters recovering that point.
-/

noncomputable section
namespace Schubert.Param
open Matrix Framed MvPolynomial

variable {k K ι α β δ : Type*} [Field k] [Field K] [Algebra k K]
  [Fintype ι] [Fintype α] [Fintype β] [DecidableEq ι] [DecidableEq α] [DecidableEq β]
  {a : ι → ℕ}

abbrev Params (α β ι δ : Type*) [Fintype β] (a : ι → ℕ) :=
  Labels α β ι δ a ⊕ ((ι × α) ⊕ ((ι × β) ⊕ (ι × β)))

abbrev RingP (k α β ι δ : Type*) [Field k] [Fintype β] (a : ι → ℕ) :=
  MvPolynomial (Params α β ι δ a) k

/-- The identity V U = 0 holds over the parameter ring. -/
def relation (k α β δ : Type*) [Field k] [Fintype α] [DecidableEq α]
    [Fintype β] (a : ι → ℕ) : Matrix ι β (RingP k α β ι δ a) :=
  project (Matrix.of fun t i => X (.inl (.inl (.inl (t,i)))))
    (Matrix.of fun i t => X (.inr (.inl (i,t))))
    (Matrix.of fun i r => X (.inr (.inr (.inl (i,r)))))

/-- The common polynomial parametrization for ALL divisors under consideration. -/
def point (k α β δ : Type*) [Field k] [Fintype α] [DecidableEq α]
    [Fintype β] (a : ι → ℕ) : Labels α β ι δ a → RingP k α β ι δ a
  | .inl (.inl p) => X (.inl (.inl (.inl p)))
  | .inl (.inr (⟨i,h⟩,r)) =>
      adjust (fun j => relation k α β δ a i j)
        (fun j => X (.inr (.inr (.inr (i,j)))))
        (fun j => X (.inl (.inl (.inr (⟨i,h⟩,j))))) r
  | .inr l => X (.inl (.inr l))

theorem vanishing (e : (ι × β) ≃ Augmented.Out α β ι a)
    (hw : relation k α β δ a ≠ 0) :
    aeval (point k α β δ a) (Augmented.jacobian k δ e) = 0 := by
  apply Augmented.jacobian_zero k e _ _ hw
  · unfold relation
    exact project_relation _ _ _
  · intro i h
    exact adjust_orthogonal _ _ _

omit [DecidableEq ι] in
/-- No division in the parametrizing polynomials. A right inverse and
normalizing functionals are chosen only for the specialization proof. -/
theorem specialize (k : Type*) [Field k] [Algebra k K]
    (v : ι → α → K) (N : Equations K ι β a) (extra : δ → K)
    (spans : LinearMap.range (Stacked.marks v Finset.univ) = ⊤)
    (u : ι → β → K) (live : ∀ i, u i ≠ 0)
    (rel : ∀ r, ∑ i, u i r • v i = 0) (coeff : ∀ i, N i (u i) = 0) :
    ∃ E : RingP k α β ι δ a →ₐ[k] K,
      (relation k α β δ a).map E = Matrix.of u ∧
      ∀ j, E (point k α β δ a j) = coordinates v N extra j := by
  obtain ⟨C,hC⟩ := exists_section v spans
  choose z hz using fun i => exists_normalizer (u i) (live i)
  let values : Params α β ι δ a → K
    | .inl l => coordinates v N extra l
    | .inr (.inl (i,t)) => C i t
    | .inr (.inr (.inl (i,r))) => u i r
    | .inr (.inr (.inr (i,r))) => z i r
  let E : RingP k α β ι δ a →ₐ[k] K := aeval values
  have hrel : (Matrix.of fun t i => v i t) * Matrix.of u = 0 := by
    ext t r
    simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_comm] using congrFun (rel r) t
  have hU : (relation k α β δ a).map E = Matrix.of u := by
    change (relation k α β δ a).map E.toRingHom = Matrix.of u
    unfold relation
    rw [map_project E.toRingHom]
    convert project_fixed _ C (Matrix.of u) hC hrel using 2
    all_goals ext i j; simp [E, values, coordinates]
  refine ⟨E,hU,?_⟩
  rintro (p|l)
  · rcases p with p|⟨⟨i,h⟩,r⟩
    · exact aeval_X values _
    have hspec : E.toRingHom ∘ (fun j => relation k α β δ a i j) = u i :=
      funext fun j => congrArg (fun M => M i j) hU
    have hz' : E.toRingHom ∘ (fun j => X (.inr (.inr (.inr (i,j))))) = z i :=
      funext fun _ => aeval_X values _
    have hb : E.toRingHom ∘ (fun j => X (.inl (.inl (.inr (⟨i,h⟩,j))))) =
        fun j => N i (Pi.single j 1) h := funext fun _ => aeval_X values _
    have hm := map_adjust E.toRingHom (fun j => relation k α β δ a i j)
      (fun j => X (.inr (.inr (.inr (i,j)))))
      (fun j => X (.inl (.inl (.inr (⟨i,h⟩,j)))))
    rw [hspec, hz', hb, adjust_fixed _ _ _ (hz i) (row_zero (N i) (u i) (coeff i) h)] at hm
    exact congrFun hm r
  · exact aeval_X values _

end Schubert.Param
