module

public import Schubert.ModelComparison

@[expose] public section

/-! # Based tests of the scheme map

At a line-intersection point, the projection on scheme-valued lifts agrees
with the unmarked chart projection. Only the reductions of the input and
solution planes are prescribed. At the residue point the lines are forced.
-/

noncomputable section
namespace Schubert.Global.Model
open AlgebraicGeometry CategoryTheory Module FrameMap FrameInputs Intrinsic Augmented
open GrassIncidence Descent

universe u
variable {α β ι K R : Type u} [Fintype α] [Fintype β] [Field K] [CommRing R] [Algebra K R]
  {a : ι → ℕ} (z : SFrame K α β a) (ρ : R →ₐ[K] K)

def LinePoint : Prop := ∀ i, finrank K ((H z.1.1).toSubmodule ⊓
    LinearMap.range (frameLin (forget z) i) : Submodule K _) = 1

theorem linePoint_of_finite [Infinite K] (dim : 0 < Fintype.card α + Fintype.card β)
    (inj : ∀ i, Function.Injective (frame (forget z) i))
    (fin : FiniteGeometric (inputPoints (forget z) inj)) : LinePoint z := by
  intro i
  have h := (finite_fiber_iff _ dim).mp (fin.rational _)
  have eq : (H z.1.1).toSubmodule = LinearMap.range (ChartInputs.inc z.1.1.mulVecLin) := by
    ext x
    rw [mem_H]
    constructor
    · intro hx
      exact ⟨x.1,Prod.ext rfl hx.symm⟩
    · rintro ⟨v,rfl⟩
      rfl
  rw [eq]
  exact h.2 (framedSolution (forget z) inj ⟨z,rfl⟩) i

variable {γ : ι → Type u} [∀ i, Fintype (γ i)]
  (D : Model α β (fun i => Fintype.card (γ i)))

abbrev BasedTarget :=
  {y : Spec ↧R ⟶ D.Y // ∀ i, Reduces ρ (D.target _ y i).toSubmodule
    (LinearMap.range (frameLin (forget z) i))}

abbrev BasedSource :=
  {x : Spec ↧R ⟶ D.X // Reduces ρ (D.source _ x).2.1.toSubmodule (H z.1.1).toSubmodule ∧
    ∀ i, Reduces ρ ((D.source _ x).1 i).toSubmodule (LinearMap.range (frameLin (forget z) i))}

def basedProj (x : BasedSource z ρ D) : BasedTarget z ρ D :=
  ⟨x.val ≫ D.proj,by rw [D.proj_apply]; exact x.property.2⟩

def basedInputs : BasedTarget z ρ D ≃ InputLifts z ρ γ :=
  Equiv.subtypeEquiv (D.target _) (fun _ => Iff.rfl)

variable (hρ : ∀ r, ρ r ≠ 0 → IsUnit r) (dim : 0 < Fintype.card α + Fintype.card β)

def basedForget (hρ : ∀ r, ρ r ≠ 0 → IsUnit r) (dim : 0 < Fintype.card α + Fintype.card β)
    (x : BasedSource z ρ D) : IncidenceLifts z ρ γ :=
  ⟨⟨(D.source _ x.val).2.1,⟨(D.source _ x.val).1,x.property.2⟩⟩,x.property.1,
    (omitLines ρ _ hρ dim (D.source _ x.val).2).property⟩

theorem basedForget_bijective (lines : LinePoint z) :
    Function.Bijective (basedForget z ρ D hρ dim) := by
  constructor
  · intro x y h
    have b : (D.source _ x.val).1 = (D.source _ y.val).1 :=
      congrArg (fun p => p.val.2.val) h
    have a : (D.source _ x.val).2.1 = (D.source _ y.val).2.1 :=
      congrArg (fun p => p.val.1) h
    apply Subtype.ext
    apply (D.source _).injective
    apply total_ext b a
    intro i
    apply Module.Grassmannian.ext
    rw [line_eq_intersection ρ hρ dim _ _ _ _ x.property.1 (x.property.2 i) (lines i)
      _ ((D.source _ x.val).2.2 i).property,
      line_eq_intersection ρ hρ dim _ _ _ _ y.property.1 (y.property.2 i) (lines i)
      _ ((D.source _ y.val).2.2 i).property,a,congrFun b i]
  · rintro ⟨⟨P,⟨B,hB⟩⟩,hp,m⟩
    choose L hL using fun i => ((meetsLine_iff_unique ρ hρ dim P (B i) _ _ hp (hB i)
      (lines i)).mp (m i)).exists
    let t : Total R α β (fun i => Fintype.card (γ i)) :=
      ⟨B,P,fun i => ⟨L i,hL i⟩⟩
    obtain ⟨x,hx⟩ := (D.source ↧R).surjective t
    refine ⟨⟨x,by rw [hx]; exact ⟨hp,hB⟩⟩,?_⟩
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun p => p.2.1) hx
    · exact Subtype.ext (congrArg (fun p => p.1) hx)

def basedIncidence (hρ : ∀ r, ρ r ≠ 0 → IsUnit r) (dim : 0 < Fintype.card α + Fintype.card β)
    (lines : LinePoint z) : BasedSource z ρ D ≃ IncidenceLifts z ρ γ :=
  Equiv.ofBijective _ (basedForget_bijective z ρ D hρ dim lines)

theorem based_square (lines : LinePoint z) (x : BasedSource z ρ D) :
    basedInputs z ρ D (basedProj z ρ D x) =
      forgetPlane z ρ (basedIncidence z ρ D hρ dim lines x) :=
  Subtype.ext (D.proj_apply _ x.val)

variable [Fintype ι] [DecidableEq (TgtIdx α β a)]
  (s : Splittings K α β (fun i => Fintype.card β - a i) γ)
  (n : Normalized s (forget z)) (op : OpenTail z.1.1 (forget z))

/-- The global scheme projection on arbitrary based tests is induced by
the same local homomorphism as in the order-two calculation. Both changes
of coordinates are equivalences and the left side uses composition with
the scheme morphism itself. -/
theorem scheme_pullback (lines : LinePoint z) (x : BasedSource z ρ D) :
    ((inputs s z ρ n hρ).symm (basedInputs z ρ D (basedProj z ρ D x))).val =
      ((incidence s z ρ n op hρ).symm (basedIncidence z ρ D hρ dim lines x)).val.comp
        (pullback s z) := by
  rw [based_square z ρ D hρ dim lines]
  exact forgetPlane_pullback s z ρ n op hρ _

end Schubert.Global.Model
