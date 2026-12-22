module

public import Schubert.AtlasOverlap

@[expose] public section

/-! # Gluing charts along the change of pivot

The cocycle follows from equality on affine test schemes. The resulting
pullback squares identify precisely when points in two charts coincide.
-/

noncomputable section
namespace Schubert.Atlas.Data
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u
variable {I : Type u} (A : Data I) (i j k : I)

theorem transition_id : A.transition i i = 𝟙 _ := by
  apply (cancel_mono (A.inc i i)).mp
  rw [A.transition_inc,Category.id_comp]
  exact (A.same_eq (A.same_change i i)).symm

abbrev triple := pullback (A.inc i j) (A.inc i k)
abbrev base : A.triple i j k ⟶ A.X i := pullback.fst _ _ ≫ A.inc i j
abbrev second : A.triple i j k ⟶ A.X j := pullback.fst _ _ ≫ A.changeChart i j
abbrev third : A.triple i j k ⟶ A.X k := pullback.snd _ _ ≫ A.changeChart i k

theorem same_second : A.Same (A.base i j k) (A.second i j k) :=
  A.same_comp (A.same_change i j) _

theorem same_third : A.Same (A.base i j k) (A.third i j k) := by
  unfold base
  rw [pullback.condition]
  exact A.same_comp (A.same_change i k) _

def rotate : A.triple i j k ⟶ A.triple j k i :=
  pullback.lift (A.factor (A.same_trans (A.same_symm (A.same_second i j k))
    (A.same_third i j k))) (pullback.fst _ _ ≫ A.transition i j)
    (by rw [A.factor_inc, Category.assoc, A.transition_inc])

theorem rotate_snd :
    A.rotate i j k ≫ pullback.snd _ _ = pullback.fst _ _ ≫ A.transition i j :=
  pullback.lift_snd _ _ _

theorem rotate_same : A.Same (A.base i j k) (A.rotate i j k ≫ A.base j k i) := by
  unfold base
  rw [← Category.assoc,rotate,pullback.lift_fst,A.factor_inc]
  exact A.same_second i j k

theorem cocycle : A.rotate i j k ≫ A.rotate j k i ≫ A.rotate k i j = 𝟙 _ := by
  apply (cancel_mono (A.base i j k)).mp
  rw [Category.assoc, Category.assoc, Category.id_comp]
  symm
  exact A.same_eq (A.same_trans (A.rotate_same i j k)
    (A.same_comp (A.same_trans (A.rotate_same j k i)
      (A.same_comp (A.rotate_same k i j) _)) _))

/-- The actual scheme gluing instructions. -/
def glue : Scheme.GlueData.{u} where
  J := I
  U := A.X
  V ij := (A.overlap ij.1 ij.2).toScheme
  f := A.inc
  f_id i := by
    change IsIso (A.overlap i i).ι
    apply isIso_of_isOpenImmersion_of_opensRange_eq_top
    apply TopologicalSpace.Opens.ext
    change Set.range (A.overlap i i).ι = Set.univ
    rw [Scheme.Opens.range_ι,A.overlap_self]
    rfl
  t := A.transition
  t_id := A.transition_id
  t' := A.rotate
  t_fac := A.rotate_snd
  cocycle := A.cocycle
  f_open _ _ := inferInstance

abbrev scheme : Scheme.{u} := A.glue.glued
abbrev chart (i : I) : A.X i ⟶ A.scheme := A.glue.ι i

variable {i j} {T : Scheme.{u}}

theorem same_iff (a : T ⟶ A.X i) (b : T ⟶ A.X j) :
    A.Same a b ↔ a ≫ A.chart i = b ≫ A.chart j := by
  have comp : A.changeChart i j ≫ A.chart j = A.inc i j ≫ A.chart i := by
    rw [← A.transition_inc,Category.assoc]
    exact A.glue.glue_condition i j
  constructor
  · intro h
    have eq := A.same_comp (A.same_change i j) (A.factor h)
    rw [A.factor_inc] at eq
    have h' := A.same_eq (A.same_trans (A.same_symm h) eq)
    rw [h',Category.assoc,comp,← Category.assoc,A.factor_inc]
  · intro h
    obtain ⟨l,hl,hl'⟩ := PullbackCone.IsLimit.lift' (A.glue.vPullbackConeIsLimit i j) a b h
    let m : T ⟶ (A.overlap i j).toScheme := l
    have e : m ≫ A.inc i j = a := hl
    have e' : m ≫ A.changeChart i j = b := by
      rw [← A.transition_inc]
      exact hl'
    rw [← e,← e']
    exact A.same_comp (A.same_change i j) m

theorem chart_eq_iff {R : CommRingCat.{u}} (a : Spec R ⟶ A.X i) (b : Spec R ⟶ A.X j) :
    a ≫ A.chart i = b ≫ A.chart j ↔ A.read i a = A.read j b :=
  (A.same_iff a b).symm.trans A.same_affine

end Schubert.Atlas.Data
