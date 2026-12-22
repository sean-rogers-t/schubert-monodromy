module

public import Schubert.AtlasPoints
public import Schubert.AffineChart
public import Schubert.PivotOpen
public import Schubert.PlaneGlue
public import Schubert.RepresentProducts
public import Mathlib.AlgebraicGeometry.ResidueField

@[expose] public section

/-! # The Grassmannian of a finite free ambient module

An affine chart fixes the pivot columns of the universal quotient to
the identity. The locus on any affine test is defined by an ideal of
full minors. All points are covered by choosing pivots over the residue
fields. The affine gluing theorem supplies the last descent condition.
-/

noncomputable section
namespace Schubert.Atlas
open CategoryTheory AlgebraicGeometry Module Descent Global

universe u

variable {R S : CommRingCat.{u}}

def outside (J : Ideal R) : (Spec R).Opens :=
  ⟨(PrimeSpectrum.zeroLocus (J : Set R))ᶜ,(PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩

theorem outside_iff (J : Ideal R) (g : Spec S ⟶ Spec R) :
    Set.range g ⊆ outside J ↔ Ideal.map (Spec.preimage g).hom J = ⊤ := by
  obtain ⟨φ,rfl⟩ := Spec.map_surjective g
  rw [Spec.preimage_map,← PrimeSpectrum.zeroLocus_empty_iff_eq_top,Set.eq_empty_iff_forall_notMem,
    Set.range_subset_iff]
  apply forall_congr'
  intro x
  change (¬ J ≤ Ideal.comap φ.hom x.asIdeal) ↔ ¬ Ideal.map φ.hom J ≤ x.asIdeal
  rw [Ideal.map_le_iff_le_comap]

variable {α β : Type u} [Fintype α] [Fintype β] {n : ℕ}

def pivotLocus (p : Fin n → α ⊕ β) (P : Plane R α β n) : (Spec R).Opens :=
  outside (chart_open.{u} p P).choose

theorem pivotLocus_iff (p : Fin n → α ⊕ β) (P : Plane R α β n) (g : Spec S ⟶ Spec R) :
    Set.range g ⊆ pivotLocus p P ↔ IsChart p (mapPlane (Spec.preimage g).hom P) :=
  (outside_iff _ g).trans ((chart_open.{u} p P).choose_spec S _).symm

theorem pivot_cover (P : Plane R α β n) (x : Spec R) : ∃ p, x ∈ pivotLocus p P := by
  let g := (Spec R).fromSpecResidueField x
  obtain ⟨p,hp⟩ := chart_field (mapPlane (Spec.preimage g).hom P)
  exact ⟨p,(pivotLocus_iff p P g).mpr hp
    ⟨IsLocalRing.closedPoint _,Scheme.fromSpecResidueField_apply x _⟩⟩

def readChart (p : Fin n → α ⊕ β) (a : Spec R ⟶ Spec (chartRing p)) :
    Plane R α β n := mapPlane (Spec.preimage a).hom (chartPoint p)

theorem readChart_iff (p : Fin n → α ⊕ β) (P : Plane R α β n) :
    IsChart p P ↔ ∃ a : Spec R ⟶ Spec (chartRing p), readChart p a = P := by
  constructor
  · intro hp
    obtain ⟨φ,h,_⟩ := (chart_iff p R P).mp hp
    exact ⟨Spec.map φ,by rw [readChart,Spec.preimage_map,h]⟩
  · rintro ⟨a,rfl⟩
    exact mapped_chart _ _

theorem readChart_injective (p : Fin n → α ⊕ β) :
    Function.Injective (readChart (R := R) p) := by
  intro a b e
  have h := (chart_iff p R (readChart p b)).mp (mapped_chart _ _)
  have eq : Spec.preimage a = Spec.preimage b := h.unique e rfl
  simpa only [Spec.map_preimage] using congrArg Spec.map eq

/-- The entire atlas, including the pivot loci of families over nonfields. -/
def grass (α β : Type u) [Fintype α] [Fintype β] (n : ℕ) :
    Data (Fin n → α ⊕ β) where
  F R := Plane R α β n
  pull g P := mapPlane (Spec.preimage g).hom P
  pull_id {R} P := by
    rw [← Spec.map_id,Spec.preimage_map]
    exact mapPlane_id P
  pull_comp f g P := by
    rw [Spec.preimage_comp]
    exact mapPlane_comp _ _ _
  ring := chartRing
  read p {_} a := readChart p a
  inj p {_} := readChart_injective p
  natural p {_ _} f a := by
    rw [readChart,readChart,Spec.preimage_comp]
    exact mapPlane_comp _ _ _
  locus p {_} P := pivotLocus p P
  locus_iff p {_ _} P f := (pivotLocus_iff p P f).trans (readChart_iff _ _)
  cover {_} P x := pivot_cover P x

theorem grass_descent (α β : Type u) [Fintype α] [Fintype β] (n : ℕ) :
    (grass α β n).DescentProperty := by
  intro R D P h
  have compat (i j : D.J) (S : Type u) [CommRing S]
      (a : Localization.Away (D.s i) →+* S) (b : Localization.Away (D.s j) →+* S)
      (he : a.comp (algebraMap R _) = b.comp (algebraMap R _)) :
      mapPlane a (P i : Plane (D.ring i) α β n) =
        mapPlane b (P j : Plane (D.ring j) α β n) := by
    have sq : Spec.map (CommRingCat.ofHom a) ≫ D.leg i =
        Spec.map (CommRingCat.ofHom b) ≫ D.leg j := by
      rw [Patch.leg,Patch.leg,← Spec.map_comp,← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext he)
    have hh := h i j ↧S _ _ sq
    change mapPlane (Spec.preimage (Spec.map (CommRingCat.ofHom a))).hom (P i) =
        mapPlane (Spec.preimage (Spec.map (CommRingCat.ofHom b))).hom (P j) at hh
    rw [Spec.preimage_map,Spec.preimage_map] at hh
    exact hh
  change ∃! Q : Plane R α β n, ∀ i : D.J, mapPlane (Spec.preimage (D.leg i)).hom Q = P i
  simp only [Patch.leg,Spec.preimage_map]
  exact plane_glue R D.s D.span P compat

/-- Representing scheme with its natural equivalence on every affine test. -/
abbrev Grass (α β : Type u) [Fintype α] [Fintype β] (n : ℕ) : Scheme.{u} :=
  (grass α β n).scheme

def grassPoints (α β : Type u) [Fintype α] [Fintype β] (n : ℕ) (R : CommRingCat.{u}) :
    (Spec R ⟶ Grass α β n) ≃ Plane R α β n :=
  (grass α β n).points R (grass_descent α β n)

theorem grassPoints_natural (φ : R ⟶ S) (x : Spec R ⟶ Grass α β n) :
    grassPoints α β n S (Spec.map φ ≫ x) = mapPlane φ.hom (grassPoints α β n R x) := by
  have h := (grass α β n).points_natural (grass_descent α β n) (Spec.map φ) x
  change mapPlane (Spec.preimage (Spec.map φ)).hom (grassPoints α β n R x) = _ at h
  rw [Spec.preimage_map] at h
  exact h.symm

/-- No external representability input remains in the incidence construction. -/
def grassModels (α β : Type u) [Fintype α] [Fintype β] : GrassModels α β where
  G := Grass α β
  points := grassPoints α β
  natural _ := grassPoints_natural

end Schubert.Atlas
