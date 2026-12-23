module

public import ThreePlane.Tangent
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
Rank accounting for framed tangent spaces. Forgetting the plane frame
discards at least the stabilizer of H. A nonzero vertical Grassmannian
tangent contributes at least one further dimension.
-/

@[expose] public section
noncomputable section

namespace ThreePlane

open Module

variable {F V U : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup U] [Module F U]

/-- The infinitesimal action of all ambient matrices on the Grassmannian. -/
def action (H : Submodule F V) : End F V →ₗ[F] (H →ₗ[F] V ⧸ H) where
  toFun X := (H.mkQ.comp X).domRestrict H
  map_add' X Y := LinearMap.ext fun v => map_add H.mkQ (X v) (Y v)
  map_smul' a X := LinearMap.ext fun v => map_smul H.mkQ a (X v)

lemma action_eq_zero {H : Submodule F V} {X : End F V} :
    action H X = 0 ↔ ∀ x ∈ H, X x ∈ H := by
  constructor
  · intro h x hx
    exact (Submodule.Quotient.mk_eq_zero H).mp (LinearMap.congr_fun h ⟨x,hx⟩)
  · intro h
    exact LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero H).mpr (h x x.property)

lemma action_surjective (H : Submodule F V) : Function.Surjective (action H) := by
  intro φ
  obtain ⟨Y, hY⟩ := φ.exists_extend
  obtain ⟨s, hs⟩ := H.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr H.mkQ_surjective)
  exact ⟨s.comp Y, LinearMap.ext fun x =>
    (LinearMap.congr_fun hs (Y x)).trans (LinearMap.congr_fun hY x)⟩

/-- Even for an arbitrary plane over the extension, a scalar derivation
admits a lift to an ambient endomorphism modulo its stabilizer. -/
lemma Connection.lift (D : Connection F V) (H : Submodule F V) :
    ∃ X, D.Moves H X := by
  let φ : H →ₗ[F] V ⧸ H :=
    { toFun := fun x => H.mkQ (D.vec x)
      map_add' := fun x y => by simp
      map_smul' := fun a x => by
        simp [D.rule] }
  obtain ⟨X, hX⟩ := action_surjective H φ
  refine ⟨X, fun x hx => (Submodule.Quotient.eq H).mp ?_⟩
  exact (LinearMap.congr_fun hX ⟨x,hx⟩).symm

variable [FiniteDimensional F V] [FiniteDimensional F U]

theorem stabilizer_dim {H : Submodule F V} {k m : ℕ}
    (hn : finrank F V = k + m) (hk : finrank F H = k) :
    k * m + finrank F (action H).ker = finrank F (End F V) := by
  have hq : finrank F (V ⧸ H) = m := by
    have := H.finrank_quotient_add_finrank
    omega
  have h := (action H).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (action_surjective H), finrank_top, finrank_linearMap,
    hk, hq] at h
  exact h

/-- The kernel of projection is viewed inside the ambient endomorphisms. -/
def vertical (T : Submodule F (V × U)) : Submodule F V :=
  T.comap (LinearMap.inl F V U)

theorem projection_rank (T : Submodule F (V × U)) :
    finrank F (T.map (LinearMap.snd F V U)) + finrank F (vertical T) = finrank F T := by
  let f := (LinearMap.snd F V U).domRestrict T
  let e : vertical T ≃ₗ[F] f.ker :=
    { toFun := fun v => ⟨⟨(v.val,0), v.property⟩, rfl⟩
      invFun := fun v => ⟨v.val.val.1, by
        have hy : v.val.val.2 = 0 := v.property
        change (v.val.val.1, 0) ∈ T
        rw [← hy]
        exact v.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun v => Subtype.ext (Subtype.ext (Prod.ext rfl
        (show (0 : U) = v.val.val.2 from Eq.symm v.property)))
      map_add' := fun x y => Subtype.ext (Subtype.ext (Prod.ext rfl (zero_add _).symm))
      map_smul' := fun a x => Subtype.ext (Subtype.ext (Prod.ext rfl (smul_zero a).symm)) }
  rw [e.finrank_eq, ← LinearMap.range_domRestrict]
  exact f.finrank_range_add_finrank_ker

end ThreePlane
