module

public import ThreeBridge.ClosedProper
public import ThreeBridge.Ideal
public import ThreeBridge.RowsCell
public import ThreeBridge.TraitFiber
public import ThreeBridge.GrassPoints

/-!
# A relative Schubert incidence scheme

For any affine base and any arrays of rows on the base, take the
closed subscheme of the actual Grassmannian product defined by all
minors, without marking, reducing or normalizing it. At a field-valued
input each row block must span the annihilator of the selected flag step.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open Module ThreePlane.Affine ThreePlane.Frame


open AlgebraicGeometry CategoryTheory ThreePlane.Trait
variable {R A B L ι : Type} [CommRing R] [CommRing A] [CommRing B] [Field L] {n k m : ℕ}
  (M : ArrayRows ι k n R)

def rule : Closed.Rule R n :=
  fun _ _ ψ W => equations (baseRows M ψ) W

theorem compatible : Closed.Compatible (rule M) := by
  intro A B _ _ g ψ W
  exact equations_map (baseRows M ψ) g W

/-- Source over the full affine base. The index m is the quotient rank. -/
abbrev family (m : ℕ) := Closed.X (compatible M) m

abbrev projection (m : ℕ) : family M m ⟶ Spec ↧R :=
  Closed.projection (compatible M) m

/-- The underlying summand of an A-valued solution. -/
def underlying (m : ℕ) (x : Spec ↧A ⟶ family M m) :=
  Closed.rawPlane (Closed.plane (compatible M) m x)

theorem underlying_map (m : ℕ) (g : A →+* B) (x : Spec ↧A ⟶ family M m) :
    underlying M m (Spec.map (CommRingCat.ofHom g) ≫ x) =
      Submodule.span B ((fun v : Fin n → A => g ∘ v) ''
        (underlying M m x : Set (Fin n → A))) := by
  unfold underlying
  rw [Closed.plane_map, Closed.rawPlane_map]

/-- All ring maps in the statement are the coordinate maps of actual
morphisms of affine schemes. -/
abbrev specRing (y : Spec ↧L ⟶ Spec ↧R) : R →+* L :=
  (Spec.preimage y).hom

def AtFlags (y : Spec ↧L ⟶ Spec ↧R) (g : ι → Frame L (Fin n))
    (a : ι → Fin k → ℕ) (m : ℕ) : Prop :=
  RowSpans g a m (baseRows M (specRing y))

variable {M} {g : ι → Frame L (Fin n)} {a : ι → Fin k → ℕ}
    {y : Spec ↧L ⟶ Spec ↧R} (hy : AtFlags M y g a m)

def liftEquiv (M : ArrayRows ι k n R) (m : ℕ) (y : Spec ↧L ⟶ Spec ↧R)
    (A : Type) [CommRing A] [Algebra L A] :
    FiberLift (projection M m) y A ≃ Closed.Lifts (compatible M) m
      ((algebraMap L A).comp (specRing y)) := by
  have he : Spec.map (CommRingCat.ofHom ((algebraMap L A).comp (specRing y))) =
      Spec.map (CommRingCat.ofHom (algebraMap L A)) ≫ y := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
    exact congrArg (fun t => Spec.map (CommRingCat.ofHom (algebraMap L A)) ≫ t)
      (Spec.map_preimage y)
  exact Equiv.subtypeEquivRight (fun _ => by rw [he])

variable [IsAlgClosed L]

/-- The full fiber of the closed scheme on finite-type algebras. -/
def allLifts (hy : AtFlags M y g a m) (hn : n = k + m)
    (A : Type) [CommRing A] [Algebra L A] [Algebra.FiniteType L A] :
    FiberLift (projection M m) y A ≃ Ambient g a m A := by
  refine (liftEquiv M m y A).trans ((Closed.points (compatible M) m _).trans
    (Grass.ambientEquiv g a hn A _ ?_))
  intro P
  exact (equations_bot _ _).trans (rowCuts_iff_ambientCuts hy (Grass.raw P))

theorem allLifts_apply (hn : n = k + m) [Algebra L A] [Algebra.FiniteType L A]
    (x : FiberLift (projection M m) y A) :
    (allLifts hy hn A x).val = underlying M m x.val := rfl

theorem allLifts_natural (hn : n = k + m) [Algebra L A] [Algebra.FiniteType L A]
    [Algebra L B] [Algebra.FiniteType L B] (x : FiberLift (projection M m) y A)
    (t : A →ₐ[L] B) :
    (allLifts hy hn B (FiberLift.map t x)).val =
      Submodule.span B ((fun v : Fin n → A ↦ t ∘ v) ''
        ((allLifts hy hn A x).val : Set (Fin n → A))) :=
  underlying_map M m t.toRingHom x.val

omit [IsAlgClosed L] in
theorem fiber_self (W : Submodule L (Fin n → L)) (f : L →ₐ[L] L) :
    fiberPlane W f = W := by
  have he : (fun v : Fin n → L => f ∘ v) = id :=
    funext fun v => funext fun i => f.commutes (v i)
  unfold fiberPlane
  rw [he, Set.image_id, Submodule.span_eq]

omit [IsAlgClosed L] in
def planesAtField (g : ι → Frame L (Fin n)) (a : ι → Fin k → ℕ) (m : ℕ) :
    Ambient g a m L ≃ ↥(solutions g a m) := by
  refine Equiv.subtypeEquivRight fun W => ?_
  constructor
  · rintro ⟨_, hdim, hc⟩
    have hd := hdim (AlgHom.id L L)
    rw [fiber_self] at hd
    exact (ambientCuts_field_iff hd).mp hc
  intro hw
  have h : Solution g a m W := hw
  exact ⟨W.exists_isCompl, fun f => by rw [fiber_self]; exact h.1,
    (ambientCuts_field_iff h.1).mpr h⟩

abbrev Above {Z Y : Scheme.{0}} (f : Z ⟶ Y) (y : Spec ↧L ⟶ Y) :=
  {w : Spec ↧L ⟶ Z // w ≫ f = y}

/-- No choice of a chart is needed to identify solutions over a field. -/
def fieldLifts (hy : AtFlags M y g a m) (hn : n = k + m) :
    Above (projection M m) y ≃ ↥(solutions g a m) := by
  refine Equiv.trans ?_ ((allLifts hy hn L).trans (planesAtField g a m))
  refine Equiv.subtypeEquivRight fun _ => ?_
  have he : CommRingCat.ofHom (algebraMap L L) = 𝟙 (CommRingCat.of L) := rfl
  rw [he, Spec.map_id, Category.id_comp]

theorem fieldLifts_apply (hn : n = k + m) (x : Above (projection M m) y) :
    (fieldLifts hy hn x).val = underlying M m x.val := rfl

omit [IsAlgClosed L] in
theorem cell_at_flags (x : ι × Fin n × Fin n → R) (a : ι → Fin k → ℕ) (m : ℕ)
    (y : Spec ↧L ⟶ Spec ↧R) :
    AtFlags (cellRows x a m) y (cellFrame (specRing y ∘ x)) a m :=
  specialize_cellRows x a m (specRing y)

end ThreePlane.Bridge
