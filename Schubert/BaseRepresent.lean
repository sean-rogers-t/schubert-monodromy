module

public import Schubert.BaseVariables
public import Mathlib.AlgebraicGeometry.AffineScheme

@[expose] public section

/-!
# The product chart represents free entries on all scheme tests
-/

noncomputable section
namespace Schubert.BaseVars
open CategoryTheory AlgebraicGeometry Atlas Opposite

universe u
variable {R S : CommRingCat.{u}} {T : Scheme.{u}}

def read (x : T ⟶ Spec R) : R ⟶ Γ(T,⊤) := (Scheme.ΓSpecIso R).inv ≫ x.appTop

theorem read_eq (x y : T ⟶ Spec R) : x = y ↔ read x = read y := by
  exact ⟨congrArg read,fun h =>
    (ΓSpec.adjunction.homEquiv T (op R)).symm.injective (unop_injective h)⟩

theorem read_comp (x : T ⟶ Spec R) (φ : S ⟶ R) :
    read (x ≫ Spec.map φ) = φ ≫ read x := by
  rw [read,Scheme.Hom.comp_appTop,← Category.assoc,← Scheme.ΓSpecIso_inv_naturality,
    Category.assoc,read]

variable {α β ι : Type u} {c : ι → ℕ} (k : Type u) [Field k]
    (p : ∀ i, Fin (c i) → α ⊕ β) (hp : ∀ i, Function.Injective (p i))

theorem universal_map (b : T ⟶ Spec ↧k) (z : ∀ i, T ⟶ Spec (chartRing (p i))) :
    ∃! u : T ⟶ Spec (coeff k p),
      u ≫ Spec.map (const k p) = b ∧ ∀ i, u ≫ Spec.map (part k p hp i) = z i := by
  obtain ⟨u,⟨hu,hv⟩,uniq⟩ := universal k p hp Γ(T,⊤) (read b) (fun i => read (z i))
  let f := (ΓSpec.adjunction.homEquiv T (op (coeff k p))) u.op
  have he : read f = u := ΓSpecIso_inv_ΓSpec_adjunction_homEquiv u
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · rw [read_eq,read_comp,he,hu]
  · intro i
    rw [read_eq,read_comp,he,hv]
  · rintro g ⟨hg,hz⟩
    rw [read_eq,he]
    apply uniq
    exact ⟨by rw [← read_comp,hg],fun i => by rw [← read_comp,hz]⟩

end Schubert.BaseVars
