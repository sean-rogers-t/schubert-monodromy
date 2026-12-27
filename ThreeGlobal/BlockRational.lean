module

public import ThreeGlobal.BlockIdeal

/-!
# Testing configurations over the rational numbers

The field of coefficients of the ideal can always be taken to be the
purely transcendental flag field over ℚ. A single embedding transports
all points of a configuration at once. Surjectivity is provided by the
finite-incidence descent, even for transcendental constant extensions.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Blocks

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Pair ThreePlane.Cover ThreePlane.Place
open Module ThreePlane.Profile

variable {K ι I : Type} [Field K] {n k m : ℕ} {a : ι → Fin k → ℕ}

open AlgebraicGeometry CategoryTheory MvPolynomial

variable [Fintype ι]

private theorem independent_comp (F : Type) [Field F] {E : Type} [Field E] [Algebra K E]
    [Algebra F K] {x : I → E} (hi : AlgebraicIndependent K x) :
    let u := (algebraMap K E).comp (algebraMap F K)
    let : Algebra F E := u.toAlgebra
    AlgebraicIndependent F x := by
  intro u v
  let : IsScalarTower F K E := IsScalarTower.of_algebraMap_eq' rfl
  exact hi.restrictScalars (algebraMap F K).injective

theorem extend_solutions (F K : Type) [Field F] [Field K] [CharZero F]
    [Algebra F K] (s : Shape a n m) :
    ∃ e : Points F ι n m a → Points K ι n m a, Function.Surjective e ∧
      (∀ P Q, profile (e P) (e Q) = profile P Q) ∧
      ∃ _ : Algebra F (Generic K ι n), ∃ f : Generic F ι n →ₐ[F] Generic K ι n,
        ∀ P, (e P).val = fieldImage f P.val := by
  obtain ⟨x,hx,he,_⟩ := generic_entries K ι n
  let u := (algebraMap K (Generic K ι n)).comp (algebraMap F K)
  let : Algebra F (Generic K ι n) := u.toAlgebra
  have hi : AlgebraicIndependent F x := independent_comp F hx
  obtain ⟨f,hf,hg⟩ := lift_entries hi
  have hu : ∀ i j r, geometricCell K ι n i j r = f (geometricCell F ι n i j r) := by
    rw [he]
    exact hg
  let e : Points F ι n m a → Points K ι n m a :=
    fun P => ⟨_, solution_fieldImage f hu P.property⟩
  refine ⟨e,?_,fun P Q => ordinary_image f hu a m P.val Q.val,u.toAlgebra,f,fun _ => rfl⟩
  have ht : AtFlags (universalRows F n a m)
      (Spec.map (CommRingCat.ofHom (f.toRingHom.comp (algebraMap (CellRing F ι n)
        (Generic F ι n))))) (geometricCell K ι n) a m := by
    rw [hf,he]
    exact specRows _ (rowSpans_aeval x a m)
  intro P
  obtain ⟨Q,hQ⟩ := descend_solution f (generic_rows F n m a) ht s.size
    (geometric_cell_finite F s).1 P
  exact ⟨Q,Subtype.ext hQ⟩

theorem rational_comparison (K : Type) [Field K] [CharZero K] (s : Shape a n m) :
    ∃ e : Points ℚ ι n m a → Points K ι n m a, Function.Surjective e ∧
      ∀ P Q, profile (e P) (e Q) = profile P Q := by
  obtain ⟨e,hs,he,_⟩ := extend_solutions ℚ K s
  exact ⟨e,hs,he⟩

theorem rational_test (K : Type) [Field K] [CharZero K] [Finite I] (s : Shape a n m)
    (D : I → I → ℕ) :
    Occurs ℚ n m a D ↔ ∃ p : I → Points K ι n m a, pattern p = D := by
  rw [occurs_iff s]
  obtain ⟨e,hs,he⟩ := rational_comparison K s
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨e ∘ p,funext fun i => funext fun j => congrArg Prod.fst (he _ _)⟩
  rintro ⟨p,rfl⟩
  choose u hu using fun i => hs (p i)
  refine ⟨u,?_⟩
  funext i j
  unfold pattern
  rw [← hu i,← hu j,he]

end ThreePlane.Blocks
