module

public import Schubert.StalkSlice

@[expose] public section

/-! # Compatibility of the universal centered maps with projection -/

noncomputable section
namespace Schubert.Stalk
open AlgebraicGeometry CategoryTheory FrameMap GrassIncidence Descent Global Witness Jet

universe u
variable {K α β ι : Type u} [Field K] [Fintype α] [Fintype β] [Fintype ι]
  {a : ι → ℕ} [DecidableEq (TgtIdx α β a)] {γ : ι → Type u} [∀ i, Fintype (γ i)]
  (z : SFrame K α β a) (s : Splittings K α β (fun i => Fintype.card β - a i) γ)
  (norm : Normalized s (FrameMap.forget z))
  (dim : 0 < Fintype.card α + Fintype.card β) (lines : Model.LinePoint z)
  (op : OpenTail z.1.1 (FrameMap.forget z))
  (D : Model α β (fun i => Fintype.card (γ i))) (x : Spec ↧K ⟶ D.X)
  (hx : (D.source _ x).2.1 = H z.1.1)
  (hy : ∀ i, ((D.source _ x).1 i).toSubmodule = LinearMap.range (frameLin (FrameMap.forget z) i))

attribute [local instance] algebra


include norm dim lines op hx hy in
theorem value_projection {R : Type u} [CommRing R] [Algebra K R]
    (ρ : R →ₐ[K] K) (hρ : ∀ r, ρ r ≠ 0 → IsUnit r) (p : TestPoint (sourceI_le s z) ρ) :
    ∃ q : TestPoint (targetI_le s z) ρ, q.val = p.val.comp (pullback s z) ∧
      (source z s D x norm dim lines op hx hy).value ρ hρ p ≫ D.proj =
        (target z s D x norm hy).value ρ hρ q := by
  let q := (targetPoints s z ρ norm hρ).symm
    (projection s z ρ (sourcePoints s z ρ norm op hρ p))
  refine ⟨q,projection_pullback s z ρ norm op hρ p,?_⟩
  have eq : readTarget s z ρ norm q = output s z ρ (readSource s z ρ norm p) := by
    apply (unframe_bijective s z ρ).injective
    exact (targetPoints s z ρ norm hρ).apply_symm_apply _
  apply (chart_square z dim lines s norm op D ρ hρ (readSource s z ρ norm p)).trans
  exact congrArg (fun r => (targetChart z s D ρ norm hρ r).val) eq.symm

theorem Chart.univ_commute {X Y : Scheme.{u}} {x : Spec ↧K ⟶ X} (f : X ⟶ Y)
    {σ τ : Type u} {v : σ → K} {w : τ → K} {I : Ideal (MvPolynomial σ K)}
    {J : Ideal (MvPolynomial τ K)} {h : I ≤ RingHom.ker (evalK v).toRingHom}
    {j : J ≤ RingHom.ker (evalK w).toRingHom}
    (c : Chart h x) (d : Chart j (x ≫ f)) (g : Local j →+* Local h)
    (sq : ∀ (R : Type u) [CommRing R] [Algebra K R] (ρ : R →ₐ[K] K)
      (hρ : ∀ r, ρ r ≠ 0 → IsUnit r) (p : TestPoint h ρ),
      ∃ q : TestPoint j ρ, q.val = p.val.comp g ∧
        c.value ρ hρ p ≫ f = d.value ρ hρ q) :
    Spec.map (CommRingCat.ofHom g) ≫ d.univ = c.univ ≫ f := by
  obtain ⟨q,hq,eq⟩ := sq (Local h) (aug h) (aug_unit h) (generic h)
  have he : q.val = g := hq.trans (RingHom.id_comp g)
  have a := d.specializes (R:=Local h) (aug h) (aug_unit h) q
  rw [he] at a
  exact a.trans eq.symm

include norm dim lines op hx hy in
theorem univ_projection :
    Spec.map (CommRingCat.ofHom (pullback s z)) ≫ (target z s D x norm hy).univ =
      (source z s D x norm dim lines op hx hy).univ ≫ D.proj := by
  exact Chart.univ_commute _ _ _ _
    (fun _ _ _ => value_projection z s norm dim lines op D x hx hy)

omit [∀ i, Fintype (γ i)] in
theorem pull_scalar :
    (pullback s z).comp (scalar (targetI_le s z)) = scalar (sourceI_le s z) := by
  apply RingHom.ext
  intro t
  change pullback s z (localMap _ _ _ (MvPolynomial.C t)) = localMap _ _ _ (MvPolynomial.C t)
  rw [pullback_apply,MvPolynomial.aeval_C]
  rfl

end Schubert.Stalk
