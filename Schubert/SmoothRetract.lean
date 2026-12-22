module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Stalk

@[expose] public section

/-! # Detecting smoothness via factorizations over local test rings

For a map of finite presentation, formal smoothness on every stalk
suffices. It is enough to factor the canonical local test through a
formally smooth affine scheme. The map on stalks exhibits the original
algebra as a retract, so square-zero lifts descend.
-/

namespace Schubert.Smoothing
open CategoryTheory AlgebraicGeometry IsLocalRing
universe u

/-- Formal smoothness descends along an algebra retract. -/
theorem retract {R S T U : CommRingCat.{u}} (f : R ⟶ S) (g : S ⟶ T) (h : T ⟶ U)
    [IsIso (g ≫ h)] (smooth : (f ≫ g).hom.FormallySmooth) : f.hom.FormallySmooth := by
  let r := h ≫ inv (g ≫ h)
  have eq : g ≫ r = 𝟙 S := by rw [show r = h ≫ inv (g ≫ h) from rfl,← Category.assoc,IsIso.hom_inv_id]
  let := f.hom.toAlgebra
  let := (f ≫ g).hom.toAlgebra
  let i : S →ₐ[R] T := { g.hom with commutes' := fun _ => rfl }
  let p : T →ₐ[R] S := { r.hom with
    commutes' := fun x => congrArg (fun u : S ⟶ S => u.hom (f.hom x)) eq }
  have e : p.comp i = AlgHom.id R S := by
    ext x
    exact congrArg (fun u : S ⟶ S => u.hom x) eq
  have sm : Algebra.FormallySmooth R T := smooth
  apply Algebra.FormallySmooth.iff_comp_surjective.mpr
  intro B _ _ I hI a
  obtain ⟨b,hb⟩ := Algebra.FormallySmooth.comp_surjective R T I hI (a.comp p)
  exact ⟨b.comp i,by rw [← AlgHom.comp_assoc,hb,AlgHom.comp_assoc,e,AlgHom.comp_id]⟩

/-- Formal smoothness of an affine coordinate map passes to all stalks. -/
theorem affine_stalk {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (h : φ.hom.FormallySmooth) (x : Spec S) :
    ((Spec.map φ).stalkMap x).hom.FormallySmooth := by
  have app : (Spec.map φ).appTop.hom.FormallySmooth := by
    apply (RingHom.FormallySmooth.respectsIso.cancel_right_isIso _ (Scheme.ΓSpecIso S).hom).mp
    change ((Spec.map φ).appTop ≫ _).hom.FormallySmooth
    rw [Scheme.ΓSpecIso_naturality]
    exact (RingHom.FormallySmooth.respectsIso.cancel_left_isIso (Scheme.ΓSpecIso R).hom φ).mpr h
  rw [formallySmooth_stalkMap_iff ⊤ (isAffineOpen_top _) ⊤ (isAffineOpen_top _)
    (by simp) (show x ∈ (⊤ : (Spec S).Opens) from trivial)]
  let := (Spec.map φ).appTop.hom.toAlgebra
  have sm : Algebra.FormallySmooth Γ(Spec R,⊤) Γ(Spec S,⊤) := app
  exact inferInstanceAs (Algebra.IsSmoothAt Γ(Spec R,⊤) _)

end Schubert.Smoothing
