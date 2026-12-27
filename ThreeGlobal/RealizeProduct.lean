module

public import ThreeGlobal.RealizeRadical

/-!
# Joint independence over the outer parameter field

Given a family of surjective actions on the same full tower, it suffices
to pull back each individual quadratic character from its own flag
projection. No assumption of independence, even in pairs, is made.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open Equiv Wreath Finset

variable {K F L G P Ω I ι κ : Type} [Field K] [Field F] [Field L] [Algebra F L]
  [Group G] [Group P] [CharZero L] [Infinite K] [IsAlgClosed K] [Fintype I] [Fintype ι]
  [DecidableEq ι] [Fintype κ] {d : ℕ} [Algebra (ParameterRing K ι κ d) F]
  [IsFractionRing (ParameterRing K ι κ d) F]
  {u : G →* (L ≃ₐ[F] L)} {f : I → G →* P} {α : P →* Perm Ω}
  {A S : I → ι → Submodule K (Vector K d)}

/-- Surjectivity of the entire joint map. The hypothesis on radicals
is a condition on single projections in the common field. -/
theorem independent_product (full : Full α) (faith : Function.Injective α)
    (onto : ∀ i, Function.Surjective (f i))
    (base : ∀ z, (∀ g, u g z = z) → ∃ a, algebraMap F L a = z)
    (small : Fintype.card κ < d) (apart : ∀ i j, i ≠ j → ∀ k, ¬ A j k ≤ S i k)
    (rad : ∀ i χ, ∃ x, Radical u (f i) χ x ∧ InvariantFraction κ (A i) (S i) x) :
    Function.Surjective (tuple f) := by
  classical
  apply (independent_iff full faith onto).mpr
  intro χ eq v
  let localSign (i : I) := χ.comp (MonoidHom.mulSingle (fun _ => P) i)
  choose x hx hi using (fun i => rad i (localSign i))
  have rel (g : G) : ∏ i, localSign i (f i g) = 1 :=
    (sign_split (tuple f g) χ).symm.trans (eq g)
  have sq := independent_square_classes small apart (fun i => (hx i).nonzero)
    hi (radical_product base hx rel)
  rw [sign_split v χ]
  exact prod_eq_one fun i _ => (hx i).trivial (onto i) (sq i) (v i)

end ThreePlane.Exchange.Realize
