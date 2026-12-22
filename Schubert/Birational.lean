module

public import Schubert.FiniteTarget
public import Schubert.CommonTangent
import Mathlib.FieldTheory.PurelyInseparable.Basic

@[expose] public section

/-!
# The field of a ramified lift

Every embedding over the target field sends the marked parameters to
another ramified lift. Geometric uniqueness forces each embedding to
fix the source coordinates and hence every fraction in them. In
characteristic zero a separable extension with a single embedding
into an algebraic closure is trivial.
-/

namespace Schubert.FrameMap
open Matrix Augmented Derivative Framed MvPolynomial

variable {k K α β ι : Type*} [Field k] [Field K] [Algebra k K]
  [Fintype α] [Fintype β] [Fintype ι] [DecidableEq ι] [DecidableEq β] {a : ι → ℕ}

theorem ramified_map {E : Type*} [Field E] [Algebra K E]
    (e : (ι × β) ≃ Out α β ι a) (z : SFrame K α β a) (y : ι × β → K)
    (ne : y ≠ 0) (hl : y ᵥ* raw e z.2.1 z.2.2.2 = 0) :
    ¬ Function.Surjective (differential (mapSource E z)) := by
  let φ := algebraMap K E
  apply ramified e _ (φ ∘ y)
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp ne
    exact Function.ne_iff.mpr ⟨j, (map_ne_zero_iff φ φ.injective).mpr hj⟩
  have raw' : raw e (mapSource E z).2.1 (mapSource E z).2.2.2 =
      (raw e z.2.1 z.2.2.2).map φ := by
    ext p j
    simp only [raw, of_apply, map_apply]
    cases e j <;> simp only [apply_ite φ, map_zero] <;> rfl
  rw [raw']
  funext j
  rw [← φ.map_vecMul, hl, Pi.zero_apply, map_zero, Pi.zero_apply]

/-- Under geometric uniqueness the target entries generate the entire
function field of the ramified prime. -/
theorem birational [CharZero K] (e : (ι × β) ≃ Out α β ι a)
    (z : SFrame K α β a) (prime : GenericDivisor k (entries z))
    (alg : Algebra.IsAlgebraic (IntermediateField.adjoin k (targetEntries (forget z))) K)
    (y : ι × β → K) (ne : y ≠ 0) (hl : y ᵥ* raw e z.2.1 z.2.2.2 = 0)
    (uniq : ∀ w : SFrame (AlgebraicClosure K) α β a,
      forget w = mapTarget (AlgebraicClosure K) (forget z) →
      ¬ Function.Surjective (differential w) → w = mapSource (AlgebraicClosure K) z) :
    IntermediateField.adjoin k (targetEntries (forget z)) = ⊤ := by
  let F := IntermediateField.adjoin k (targetEntries (forget z))
  let incl := IsScalarTower.toAlgHom k K (AlgebraicClosure K)
  have fixed (f : K →ₐ[F] AlgebraicClosure K) (j) : f (entries z j) = incl (entries z j) := by
    have fixes (x : K) (hx : x ∈ targetEntries (forget z)) :
        f x = algebraMap K (AlgebraicClosure K) x := by
      let t : F := ⟨x, IntermediateField.subset_adjoin k _ hx⟩
      exact (f.commutes t).trans (IsScalarTower.algebraMap_apply F K (AlgebraicClosure K) t)
    let _ := f.toRingHom.toAlgebra
    have eq := uniq (mapSource (AlgebraicClosure K) z) (by
      refine (map_forget (AlgebraicClosure K) z).trans ?_
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
      · funext i r
        exact fixes _ (.inl (.inl (.inl ⟨i, r, rfl⟩)))
      · funext i r
        exact fixes _ (.inl (.inl (.inr ⟨i, r, rfl⟩)))
      · funext i
        exact Matrix.ext fun r j => fixes _ (.inl (.inr ⟨i, r, j, rfl⟩))
      · funext i
        exact Matrix.ext fun r j => fixes _ (.inr ⟨i, r, j, rfl⟩))
      (ramified_map e z y ne hl)
    have test := congrFun (congrArg entries eq) j
    rcases j with ((⟨_,_⟩ | ⟨⟨_,_⟩,_⟩) | (⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩)) <;> exact test
  have only : Subsingleton (K →ₐ[F] AlgebraicClosure K) := by
    constructor
    intro f g
    let eval : MvPolynomial (Labels α β ι (Extra α β a) a) k →ₐ[k] K := aeval (entries z)
    have eq : (f.restrictScalars k).comp eval = (g.restrictScalars k).comp eval := by
      apply MvPolynomial.algHom_ext
      intro j
      simp only [AlgHom.comp_apply, eval, aeval_X]
      exact (fixed f j).trans (fixed g j).symm
    apply AlgHom.ext
    intro x
    obtain ⟨p, q, hq, hx⟩ := prime.generates x
    rw [(eq_div_iff hq).mpr hx, map_div₀, map_div₀]
    exact congrArg₂ (· / ·) (DFunLike.congr_fun eq p) (DFunLike.congr_fun eq q)
  have : IsPurelyInseparable F K := (isPurelyInseparable_iff_subsingleton_emb F K).mpr only
  have : Algebra.IsSeparable F K := by infer_instance
  apply top_unique
  intro x _
  obtain ⟨t, rfl⟩ := IsPurelyInseparable.surjective_algebraMap_of_isSeparable F K x
  exact t.property

end Schubert.FrameMap
