module

public import Schubert.UniqueMarked
public import Schubert.FiberDescent
public import Schubert.UnframedBranchScheme

@[expose] public section

/-!
# Birationality at the actual branch and ramification generic points

Geometric uniqueness over the framed point is checked against *every*
scheme-valued lift over extensions of its field. Field amalgamation
descends uniqueness and gives an isomorphism on the residue fields.
-/

noncomputable section
namespace Schubert.Divisorial
open CategoryTheory hiding forget
open AlgebraicGeometry Module Relative Global FrameMap FrameInputs Intrinsic
open Reindex Augmented MvPolynomial

universe u
variable {α β ι K : Type u} [Field K] [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (k : Type u) [Field k] [Algebra k K]

open CategoryTheory.Limits FiberDescent

variable [CharZero k] [DecidableEq β] [DecidableEq ι]
    {e : (ι × β) ≃ Out α β ι a}

theorem unique_over {T : Data K α β a} {z : SFrame K α β a}
    (hk : 0 < Fintype.card α) (hz : AtFrame T z) (hs : Survives k e z)
    (hx : point k T ∈ ramificationSet k α β a) :
    UniqueOver (projection k α β a) (ramificationSet k α β a) (marked k (a:=a) T) := by
  classical
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  intro E _ i v hv he
  let : Algebra K E := i.toAlgebra
  let : Algebra k E := (i.comp (algebraMap k K)).toAlgebra
  let φ : K →ₐ[k] E := { i with commutes' := fun _ => rfl }
  have nat : Spec.map (CommRingCat.ofHom i) ≫ marked k (a := a) T =
      marked k (a := a) (mapTotal i T) := marked_natural k φ T
  rw [← Category.assoc,nat] at he
  rw [nat]
  have eq : point k (mapTotal i T) = point k T := by
    unfold point
    rw [← nat]
    exact congrArg (marked k (a := a) T) (Subsingleton.elim _ _)
  refine only_lift k hk hs.sizes hs.total _ (eq.symm ▸ hx) ?_ v hv he
  have hi : mapInputs i T.1 =
      inputPoints (mapTarget E (forget z)) (extended_frames hs) := by
    rw [← hz.inputs]
    exact funext fun j => Grassmannian.ext
      (congrFun (input_extension (E := E) (forget z) hz.full) j)
  change ∃! H : SolutionsGr E α β, Critical (d := fun j => Fintype.card β - a j) H
    (mapInputs i T.1)
  rw [hi]
  exact one_critical hs E

def RationalAt (α β : Type u) [Fintype α] [Fintype β] (a : ι → ℕ)
    (b : Base k α β a) : Prop :=
  letI := BranchChart.coeffAlgebra prod.fst b
  ∃ I : Type u, Finite I ∧ Nat.card I + 1 = BranchChart.inputDimension α β a ∧
    Nonempty (FractionRing (MvPolynomial I k) ≃ₐ[k] (Base k α β a).residueField b)

theorem birational {x : Relative.Marked k α β a}
    (hk : 0 < Fintype.card α) (h : TopFrame k e x) (hx : x ∈ ramificationSet k α β a) :
    (∀ y ∈ ramificationSet k α β a, projection k α β a y = projection k α β a x → y = x) ∧
    Function.Bijective ((projection k α β a).residueFieldMap x).hom ∧
    RationalAt k α β a (projection k α β a x) := by
  classical
  obtain ⟨q,hq,T,hz,-,hs,rfl⟩ := h
  let K := FractionRing (MvPolynomial (SrcIdx α β a) k ⧸ q)
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have h := unique_over k hk hz hs hx
  refine ⟨h.unique,h.bijective hx,?_⟩
  rw [project_point,← hz.inputs]
  exact BranchChart.residue_rational hs

end Schubert.Divisorial
