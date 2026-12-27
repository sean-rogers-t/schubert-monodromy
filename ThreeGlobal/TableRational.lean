module

public import ThreeGlobal.TableIdeal

/-!
# The same rank tables occur over every characteristic-zero constant field
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Tables

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Pair ThreePlane.Cover ThreePlane.Place
open Module ThreePlane.Profile ThreePlane.Blocks

variable {K ι I J : Type} [Field K] {n k m : ℕ} {a : ι → Fin k → ℕ}

theorem image_intersections {F E L : Type} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra F L] (f : E →ₐ[F] L) (S : Finset I)
    (p : I → Submodule E (Fin n → E)) :
    fieldImage f (S.inf p) = S.inf (fun i => fieldImage f (p i)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty,Finset.inf_empty]
    apply Submodule.eq_of_le_of_finrank_eq le_top
    rw [fieldImage_finrank]
    simp
  | @insert i S _ ih => rw [Finset.inf_insert, Finset.inf_insert,image_inf,ih]

variable [Fintype ι]

theorem extend_tables (F K : Type) [Field F] [Field K] [CharZero F] [Algebra F K] (s : Shape a n m) :
    ∃ e : Points F ι n m a → Points K ι n m a, Function.Surjective e ∧
      (∀ P Q, profile (e P) (e Q) = profile P Q) ∧
      ∀ (p : I → Points F ι n m a) (S : Finset I), ranksOf (e ∘ p) S = ranksOf p S := by
  obtain ⟨e,hs,he,_,f,hf⟩ := extend_solutions F K s
  refine ⟨e,hs,he,fun p S => ?_⟩
  have h1 := image_intersections f S (fun i => (p i).val)
  have h2 : (S.inf fun i => ((e ∘ p) i).val) = _ :=
    (congrArg (fun b => S.inf b) (funext fun i => hf (p i))).trans h1.symm
  exact (congrArg (fun T : Submodule (Generic K ι n) (Fin n → Generic K ι n) =>
    finrank (Generic K ι n) T) h2).trans (fieldImage_finrank f _)

/-- Properness of a polynomial ideal over the purely transcendental flag
field over ℚ tests simultaneous realization over arbitrary constants. -/
theorem rational_test (K : Type) [Field K] [CharZero K] [Finite I] [Finite J] (s : Shape a n m)
    (D : I → I → ℕ) (S : J → Finset I) (r : J → ℕ) :
    Occurs ℚ n m a D S r ↔
      ∃ p : I → Points K ι n m a, pattern p = D ∧ ∀ j, ranksOf p (S j) = r j := by
  rw [occurs_iff s]
  obtain ⟨e,hs,he,ht⟩ := extend_tables (I := I) ℚ K s
  constructor
  · rintro ⟨p,rfl,h⟩
    exact ⟨e ∘ p,funext fun i => funext fun j => congrArg Prod.fst (he _ _),
      fun j => (ht p _).trans (h j)⟩
  rintro ⟨p,rfl,h⟩
  choose u hu using fun i => hs (p i)
  have hp : e ∘ u = p := funext hu
  refine ⟨u,?_,fun j => (ht u _).symm.trans (by rw [hp,h])⟩
  funext i j
  unfold pattern
  rw [← hu i,← hu j,he]

end ThreePlane.Tables
