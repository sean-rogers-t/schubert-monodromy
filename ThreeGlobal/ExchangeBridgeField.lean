module

public import ThreeGlobal.ProfileFree
import ThreeGlobal.DualField
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Automorphisms over the free arrows

The frame chart recovers both the flag coordinates and the chosen bases.
Adjoin the bases by independent variables over the geometric flag field.
Every automorphism over the flag coordinates extends while fixing these
variables, and every automorphism over the arrows restricts to the
geometric flag field.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open MvPolynomial ThreePlane.Frame ThreePlane.Bridge ThreePlane.Place
open ThreePlane.Pair ThreePlane.Profile

variable {K L E ι : Type} [Field K] [Field L] [Field E] {n : ℕ}

/-- Fixing all free-arrow coordinates is equivalent to fixing both
the flag coordinates and the frame variables. -/
theorem fixes_arms_iff [Algebra K L] (x : ↥(strictIndices ι n) → L)
    (Z : Bases ι n L) (τ : L ≃ₐ[K] L) :
    (∀ t, τ (entries (arms x Z) t) = entries (arms x Z) t) ↔
      (∀ t, τ (x t) = x t) ∧ ∀ t, τ (Z.entries t) = Z.entries t := by
  let g := τ.toAlgHom.toRingHom
  have he : entries (arms (g ∘ x) (Z.map g)) = g ∘ entries (arms x Z) := by
    rw [arms_map,entries_map]
  constructor
  · intro hf
    have hh := congrArg unpack (he.trans (funext hf))
    rw [unpack_entries,unpack_entries] at hh
    obtain ⟨hx,hz⟩ := arms_injective hh
    exact ⟨congrFun hx,congrFun (congrArg Bases.entries hz)⟩
  rintro ⟨hx,hz⟩
  rw [show g ∘ x = x from funext hx,
    show Z.map g = Z from Bases.entries_injective (funext hz)] at he
  exact congrFun he.symm

/-- Adjoin independent frame variables and extend coefficientwise,
before passing to an algebraic closure. -/
private theorem free_frames (K E ι : Type) [Field K] [Field E] [Algebra K E] (n : ℕ) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : IsAlgClosed L)
      (f : E →ₐ[K] L) (Z : Bases ι n L),
      (∀ x : ↥(strictIndices ι n) → E, AlgebraicIndependent K x →
        AlgebraicIndependent K (entries (arms (f.toRingHom ∘ x) Z))) ∧
      ∀ σ : E ≃ₐ[K] E, ∃ τ : L ≃ₐ[K] L,
        (∀ z, τ (f z) = f (σ z)) ∧ ∀ t, τ (Z.entries t) = Z.entries t := by
  let A := MvPolynomial (WIndex ι n) E
  let T := FrameField ι n E
  let L := AlgebraicClosure T
  let f := IsScalarTower.toAlgHom K E L
  let g := IsScalarTower.toAlgHom E T L
  let Z := (genericBases ι n E).map g.toRingHom
  refine ⟨L,inferInstance,inferInstance,inferInstance,f,Z,?_,?_⟩
  · intro x hi
    have hz : AlgebraicIndependent E Z.entries :=
      (free_variables E (WIndex ι n)).map (f := g) g.injective.injOn
    have hx : AlgebraicIndependent K (f.toRingHom ∘ x) := hi.map (f := f) f.injective.injOn
    exact independent_of_frames (hx.sumElim_of_tower (fun _ ⟨i,he⟩ => ⟨x i,he⟩) hz)
  intro σ
  obtain ⟨τ,_,ht,_⟩ := Duality.lift_coordinates T L (MvPolynomial.mapAlgEquiv (WIndex ι n) σ)
  refine ⟨τ,?_,?_⟩
  · intro z
    change τ (algebraMap E L z) = algebraMap E L (σ z)
    rw [IsScalarTower.algebraMap_apply E A L, IsScalarTower.algebraMap_apply E A L (σ z),
      ht, MvPolynomial.algebraMap_eq, MvPolynomial.mapAlgEquiv_apply, MvPolynomial.map_C]
    rfl
  intro t
  have he : Z.entries t = algebraMap A L (X t) := by
    rw [IsScalarTower.algebraMap_apply A T L]
    rfl
  rw [he, ht, MvPolynomial.mapAlgEquiv_apply, MvPolynomial.map_X]

/-- Restrict an automorphism fixing the chosen flag coordinates through
an arbitrary embedding of the geometric flag field. -/
theorem descend_coordinates [Algebra K L] (f : Generic K ι n →ₐ[K] L)
    (x : ↥(strictIndices ι n) → L)
    (hf : f.toRingHom.comp (algebraMap (CellRing K ι n) (Generic K ι n)) =
      (aeval (R := K) x).toRingHom)
    (τ : L ≃ₐ[K] L) (ht : ∀ t, τ (x t) = x t) :
    ∃ σ : Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n,
      ∀ z, τ (f z) = f (σ z) := by
  let R := CellRing K ι n
  let F := CellField K ι n
  let E := Generic K ι n
  have hp : τ.toAlgHom.comp (aeval (R := K) x) = aeval (R := K) x := by
    apply MvPolynomial.algHom_ext
    intro t
    rw [AlgHom.comp_apply,aeval_X]
    exact ht t
  have hr (p : R) : τ (f (algebraMap F E (algebraMap R F p))) =
      f (algebraMap F E (algebraMap R F p)) := by
    rw [← IsScalarTower.algebraMap_apply]
    have he : f (algebraMap R E p) = aeval (R := K) x p := DFunLike.congr_fun hf p
    rw [he]
    exact DFunLike.congr_fun hp p
  let : Algebra E L := f.toRingHom.toAlgebra
  let : Algebra F L := (f.toRingHom.comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq' rfl
  have hF (w : F) : τ (algebraMap F L w) = algebraMap F L w := by
    obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective R w
    change τ (f (algebraMap F E _)) = f (algebraMap F E _)
    rw [map_div₀,map_div₀,map_div₀,hr,hr]
  let u : L ≃ₐ[F] L := AlgEquiv.ofCommutes τ.toRingEquiv hF
  exact ⟨u.restrictNormal E,fun z => (u.restrictNormal_commutes E z).symm⟩

/-- A single algebraically closed field in which both actions can be
computed. The restriction and extension statements are on fields, so
the same lift or descent works for all points and all tuples at once. -/
theorem framed_extension (K ι : Type) [Field K] (n : ℕ) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : IsAlgClosed L)
      (f : Generic K ι n →ₐ[K] L) (x : ↥(strictIndices ι n) → L) (Z : Bases ι n L),
      AlgebraicIndependent K x ∧ AlgebraicIndependent K (entries (arms x Z)) ∧
      f.toRingHom.comp (algebraMap (CellRing K ι n) (Generic K ι n)) =
        (aeval (R := K) x).toRingHom ∧
      (∀ i j r, cellFrame (cellOver L x) i j r = f (geometricCell K ι n i j r)) ∧
      (∀ σ : Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n,
        ∃ τ : L ≃ₐ[K] L, (∀ t, τ (entries (arms x Z) t) = entries (arms x Z) t) ∧
          ∀ z, τ (f z) = f (σ z)) ∧
      ∀ τ : L ≃ₐ[K] L, (∀ t, τ (entries (arms x Z) t) = entries (arms x Z) t) →
        ∃ σ : Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n,
          ∀ z, τ (f z) = f (σ z) := by
  obtain ⟨y,hi,hg,hy⟩ := generic_entries K ι n
  obtain ⟨L,_,_,_,f,Z,ha,hl⟩ := free_frames K (Generic K ι n) ι n
  let x := f.toRingHom ∘ y
  have hf : f.toRingHom.comp (algebraMap (CellRing K ι n) (Generic K ι n)) =
      (aeval (R := K) x).toRingHom := by
    rw [← hy]
    have he : f.comp (aeval (R := K) y) = aeval (R := K) x := by
      apply MvPolynomial.algHom_ext
      intro t
      rw [AlgHom.comp_apply,aeval_X,aeval_X]
      rfl
    exact congrArg AlgHom.toRingHom he
  refine ⟨L,inferInstance,inferInstance,inferInstance,f,x,Z,hi.map (f := f) f.injective.injOn,
    ha y hi,hf,?_,?_,?_⟩
  · intro i j r
    rw [hg]
    exact cell_image f.toRingHom y i j r
  · intro σ
    obtain ⟨τ,ht,hz⟩ := hl (σ.restrictScalars K)
    refine ⟨τ,(fixes_arms_iff x Z τ).mpr ⟨?_,hz⟩,ht⟩
    intro t
    have he : y t = algebraMap (CellField K ι n) (Generic K ι n) (cellVariables K ι n t) := by
      have e := DFunLike.congr_fun hy (X t)
      change aeval (R := K) y (X t) = _ at e
      rw [aeval_X, IsScalarTower.algebraMap_apply (CellRing K ι n) (CellField K ι n)] at e
      exact e
    change τ (f (y t)) = f (y t)
    rw [ht]
    change f (σ (y t)) = _
    rw [he,σ.commutes]
  intro τ hτ
  exact descend_coordinates f x hf τ ((fixes_arms_iff x Z τ).mp hτ).1

end ThreePlane.Exchange
