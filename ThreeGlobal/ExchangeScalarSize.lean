module

public import ThreeGlobal.ExchangeScalarGeneric

/-!
# A scalar projection preserves finite counts and detects infinity

The scalar map is injective on the points defined over the old field.
Those points suffice to witness infinity, even if the extension adds
solutions. For a finite locus, base change adds no points at all.
-/

@[expose] public section
namespace ThreePlane.Compute.Scalar

open Code QF Separate

/-- The finite number of points, or `none` for an infinite set. -/
noncomputable def size {E : Type} (S : Set E) : Option ℕ := by
  classical
  exact if S.Finite then some S.ncard else none

private theorem size_from_image {A B : Type} {S : Set A} {U : Set B} {f : A → B}
    (inj : Function.Injective f) (sub : f '' S ⊆ U)
    (eq : S.Finite → U = f '' S) : size U = size S := by
  classical
  by_cases h : S.Finite
  · rw [eq h]
    simp only [size,ite_eq_left h,ite_eq_left (h.image f),Set.ncard_image_of_injective S inj]
  have hu : ¬ U.Finite := fun fin =>
    h ((Set.finite_image_iff inj.injOn).mp (fin.subset sub))
  simp only [size,ite_eq_right h,ite_eq_right hu]

theorem size_generic {T σ E : Type} [Field E] [CharZero E] [IsAlgClosed E]
    [DecidableEq T] [Fintype σ] [Encodable σ] [DecidableEq σ]
    (x : T → E) (hx : AlgebraicIndependent ℤ x) (p : QF T σ) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L)
      (_ : Algebra (Base (Option T)) L),
      size (Code.locus L line (eliminate genericLinear (enlarge p))) =
        size {w | Holds x w p} := by
  obtain ⟨L,_,_,_,_,u,hu,hi⟩ := with_parameter x hx
  let X : Option T → L := fun i => i.elim u (algebraMap E L ∘ x)
  let j : Base (Option T) →+* L := IsFractionRing.lift
    (g := (MvPolynomial.aeval (R := ℤ) X).toRingHom) hi
  let : Algebra (Base (Option T)) L := j.toAlgebra
  have e : algebraMap (Base (Option T)) L ∘ params = X := by
    funext i
    change j (algebraMap (MvPolynomial (Option T) ℤ) _ (MvPolynomial.X i)) = X i
    exact (IsFractionRing.lift_algebraMap (K := Base (Option T))
      (g := (MvPolynomial.aeval (R := ℤ) X).toRingHom) hi _).trans (MvPolynomial.aeval_X X i)
  refine ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,?_⟩
  rw [image,e]
  let φ : (σ → E) → σ → L := fun y => algebraMap E L ∘ y
  let ψ := fun y : σ → L => Term.eval X y genericLinear
  have inj : Function.Injective (ψ ∘ φ) := generic_inj x u hu
  apply size_from_image inj
  · rintro _ ⟨y,hy,rfl⟩
    exact ⟨φ y,(enlarged _ u _ p).mpr ((holds_hom (algebraMap E L) x y p).mpr hy),rfl⟩
  intro fin
  have eq : {w | Holds X w (enlarge p)} = φ '' {w | Holds x w p} := by
    refine Eq.trans ?_ (stable L x p fin)
    exact Set.ext fun y => enlarged (algebraMap E L ∘ x) u y p
  rw [eq,Set.image_image]
  rfl

end ThreePlane.Compute.Scalar
