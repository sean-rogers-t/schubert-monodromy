module

public import ThreePlane.ChartFunctorPoints
public import ThreePlane.ChartFunctorMinors
public import ThreePlane.ChartFunctorGraph

/-!
# The graph chart functor with ordinary rank minors

For every commutative coefficient algebra, the quotient ring's points
are the usual normalized graph matrices satisfying the projected minors.
The equivalence commutes with every map of coefficient algebras.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Affine

open Module

section GraphPlanes

variable {J S : Type*} {A B : Type*} [CommRing A] [CommRing B]

/-- In the coordinates H ⊕ ker(p), the columns of the graph of Y are [I; Y]. -/
def graphColumns [DecidableEq J] (Y : Matrix S J A) : Matrix (J ⊕ S) J A :=
  Matrix.fromRows 1 Y

/-- The identity block gives a splitting over every coefficient ring. -/
theorem graphColumns_split [Fintype J] [Fintype S] [DecidableEq J] (Y : Matrix S J A) :
    (Matrix.fromCols (1 : Matrix J J A) (0 : Matrix J S A)) * graphColumns Y = 1 := by
  rw [graphColumns, Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.zero_mul, add_zero]

/-- Projection onto the first block of coordinates. -/
def front (J S A : Type*) [CommRing A] :
    ((J ⊕ S) → A) →ₗ[A] J → A := LinearMap.funLeft A A Sum.inl

/-- The Grassmannian open on which the first coordinate projection is an isomorphism. -/
abbrev OpenPlane (J S A : Type*) [CommRing A] :=
  {G : Submodule A ((J ⊕ S) → A) // Function.Bijective ((front J S A).domRestrict G)}

/-- The unique normalized lift into the plane. -/
def planeLift (G : OpenPlane J S A) : (J → A) →ₗ[A] ((J ⊕ S) → A) :=
  G.val.subtype.comp
    (LinearEquiv.ofBijective ((front J S A).domRestrict G.val) G.property).symm.toLinearMap

theorem front_planeLift (G : OpenPlane J S A) (x : J → A) :
    front J S A (planeLift G x) = x :=
  (LinearEquiv.ofBijective ((front J S A).domRestrict G.val) G.property).apply_symm_apply x

theorem planeLift_mem (G : OpenPlane J S A) (x : J → A) : planeLift G x ∈ G.val :=
  ((LinearEquiv.ofBijective ((front J S A).domRestrict G.val) G.property).symm x).property

theorem planeLift_unique (G : OpenPlane J S A) (x : J → A) (y : J ⊕ S → A)
    (hy : y ∈ G.val) (hx : front J S A y = x) : planeLift G x = y :=
  congrArg Subtype.val (G.property.1
    (a₁ := ⟨planeLift G x, planeLift_mem G x⟩) (a₂ := ⟨y, hy⟩)
    ((front_planeLift G x).trans hx.symm))

theorem range_planeLift (G : OpenPlane J S A) : (planeLift G).range = G.val := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact planeLift_mem G x
  · intro y hy
    exact ⟨front J S A y, planeLift_unique G _ y hy rfl⟩

variable [Fintype J] [DecidableEq J]

/-- The normalized columns in the ambient coordinate space. -/
def planeColumns (G : OpenPlane J S A) : Matrix (J ⊕ S) J A :=
  Matrix.toLin'.symm (planeLift G)

theorem planeColumns_apply (G : OpenPlane J S A) (x : J → A) :
    (planeColumns G).mulVec x = planeLift G x :=
  LinearMap.congr_fun (Matrix.toLin'.apply_symm_apply (planeLift G)) x

theorem graphColumns_apply (Y : Matrix S J A) (x : J → A) :
    (graphColumns Y).mulVec x = Sum.elim x (Y.mulVec x) := by
  rw [graphColumns, Matrix.fromRows_mulVec, Matrix.one_mulVec]

theorem front_graphColumns (Y : Matrix S J A) (x : J → A) :
    front J S A ((graphColumns Y).mulVecLin x) = x := by
  rw [Matrix.mulVecLin_apply, graphColumns_apply]
  rfl

/-- The graph plane of a rectangular matrix over A. -/
def graphPlane (Y : Matrix S J A) : OpenPlane J S A := by
  refine ⟨(graphColumns Y).mulVecLin.range, ?_, ?_⟩
  · rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ h
    change front J S A ((graphColumns Y).mulVecLin x) =
      front J S A ((graphColumns Y).mulVecLin y) at h
    rw [front_graphColumns, front_graphColumns] at h
    subst y
    rfl
  · intro x
    exact ⟨⟨_, x, rfl⟩, front_graphColumns Y x⟩

theorem planeLift_graphPlane (Y : Matrix S J A) (x : J → A) :
    planeLift (graphPlane Y) x = (graphColumns Y).mulVec x :=
  planeLift_unique (graphPlane Y) _ _ ⟨x, rfl⟩ (front_graphColumns Y x)

theorem planeColumns_graphPlane (Y : Matrix S J A) :
    planeColumns (graphPlane Y) = graphColumns Y := by
  apply Matrix.mulVec_injective
  funext x
  rw [planeColumns_apply, planeLift_graphPlane]

/-- Rectangular matrices are equivalent to actual submodules on the graph open. -/
def graphPlaneEquiv (J S A : Type*) [CommRing A] [Fintype J] [DecidableEq J] :
    Matrix S J A ≃ OpenPlane J S A where
  toFun := graphPlane
  invFun G := Matrix.toLin'.symm ((LinearMap.funLeft A A Sum.inr).comp (planeLift G))
  left_inv Y := by
    apply Matrix.toLin'.injective
    rw [LinearEquiv.apply_symm_apply]
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply, planeLift_graphPlane, graphColumns_apply]
    rfl
  right_inv G := by
    let Y := Matrix.toLin'.symm ((LinearMap.funLeft A A Sum.inr).comp (planeLift G))
    have he : (graphColumns Y).mulVecLin = planeLift G := by
      apply LinearMap.ext
      intro x
      rw [Matrix.mulVecLin_apply, graphColumns_apply]
      have hY : Y.mulVec x = LinearMap.funLeft A A Sum.inr (planeLift G x) :=
        LinearMap.congr_fun (Matrix.toLin'.apply_symm_apply _) x
      rw [hY]
      funext i
      cases i with
      | inl j => exact (congrFun (front_planeLift G x) j).symm
      | inr s => rfl
    apply Subtype.ext
    change (graphColumns Y).mulVecLin.range = G.val
    rw [he, range_planeLift]

/-- Scalar extension of a column space is the span of the images of its elements.
No surjectivity or flatness condition on the ring map is used. -/
theorem range_map_mulVecLin (M : Matrix S J A) (f : A →+* B) :
    (M.map f).mulVecLin.range =
      Submodule.span B ((fun v : S → A ↦ f ∘ v) '' (M.mulVecLin.range : Set (S → A))) := by
  apply le_antisymm
  · rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    refine Submodule.subset_span ⟨M.col j, ?_, rfl⟩
    exact ⟨Pi.single j 1, Matrix.mulVec_single_one M j⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨f ∘ x, funext fun i ↦ (f.map_mulVec M x i).symm⟩

theorem graphPlane_map (Y : Matrix S J A) (f : A →+* B) :
    (graphPlane (Y.map f)).val =
      Submodule.span B ((fun v : J ⊕ S → A ↦ f ∘ v) ''
        ((graphPlane Y).val : Set (J ⊕ S → A))) := by
  have he : graphColumns (Y.map f) = (graphColumns Y).map f := by
    apply Matrix.ext
    intro i j
    cases i with
    | inl i => simp [graphColumns, Matrix.one_apply, apply_ite f]
    | inr i => rfl
  change (graphColumns (Y.map f)).mulVecLin.range = _
  rw [he]
  exact range_map_mulVecLin _ _

end GraphPlanes

variable {L V I J S R τ : Type*} [Field L] [AddCommGroup V] [Module L V]
    {H P : Submodule L V} {A B : Type*} [CommRing A] [CommRing B]

variable [Algebra L A] [Algebra L B]
    (p : Retraction H) (q : Basis S L p.p.ker) (c : Basis J L H)

/-- The coordinate matrix of projection to V/P in the splitting H ⊕ ker(p),
with its entries extended from L to A. -/
def quotientMatrix (d : Basis R L (V ⧸ P)) (A : Type*) [CommRing A] [Algebra L A] :
    Matrix R (J ⊕ S) A :=
  Matrix.fromCols
    (Matrix.of fun i j ↦ algebraMap L A (d.coord i (P.mkQ (c j))))
    (Matrix.of fun i s ↦ algebraMap L A (d.coord i (P.mkQ (q s))))

variable [Fintype S]

/-- Quotient coordinates of the graph columns, written entrywise. -/
def graphProjection (d : Basis R L (V ⧸ P)) (Y : Matrix S J A) : Matrix R J A :=
  Matrix.of fun i j ↦ algebraMap L A (d.coord i (P.mkQ (c j))) +
    ∑ s, algebraMap L A (d.coord i (P.mkQ (q s))) * Y s j

/-- The projected array is exactly the product of the quotient matrix
and the split graph columns. -/
theorem graphProjection_eq_mul [Fintype J] [DecidableEq J] (d : Basis R L (V ⧸ P))
    (Y : Matrix S J A) :
    graphProjection p q c d Y = quotientMatrix p q c d A * graphColumns Y := by
  rw [quotientMatrix, graphColumns, Matrix.fromCols_mul_fromRows, Matrix.mul_one]
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply]
  rfl

theorem graphProjection_eq_projectedArray (d : Basis R L (V ⧸ P)) (Y : Matrix S J A) :
    graphProjection p q c d Y = projectedArray d c ((graphEquiv p q c A).symm Y).val := by
  apply Matrix.ext
  intro i j
  exact (graphEquiv_symm_apply p q c Y ((d.coord i).comp P.mkQ) j).symm

variable (U : τ → Submodule L V) (r : τ → ℕ)
    {T : τ → Type*} [∀ i, Finite (T i)] (d : ∀ i, Basis (T i) L (V ⧸ U i))

/-- For a normalized array, the relations are exactly the usual projected
rank equations on its free matrix of graph entries. -/
theorem relations_iff_graph
    (M : {M : Dual L V →ₗ[L] H →ₗ[L] A // Normalized p M}) :
    Relations p.p U r M.val ↔
      ∀ i, VanishingMinors (r i + 1) (graphProjection p q c (d i) (graphEquiv p q c A M)) := by
  rw [relations_iff_basis p.p U r d c M.val]
  refine (and_iff_right M.property).trans ?_
  apply forall_congr'
  intro i
  rw [graphProjection_eq_projectedArray, Equiv.symm_apply_apply]

/-- Record the normalization bundled with a point. -/
def normalizedPoints (A : Type*) [CommRing A] [Algebra L A] :
    {M : Dual L V →ₗ[L] H →ₗ[L] A // Relations p.p U r M} ≃
      {M : {M : Dual L V →ₗ[L] H →ₗ[L] A // Normalized p M} // Relations p.p U r M.val} where
  toFun M := ⟨⟨_, M.property.1⟩, M.property⟩
  invFun M := ⟨M.val.val, M.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (b : Basis I L (Dual L V))

/-- The A-points of the polynomial quotient are naturally the rectangular
graph matrices whose ordinary projected minors vanish, including for
nonreduced A. All bases are arbitrary. -/
def chartGraphEquiv (A : Type*) [CommRing A] [Algebra L A] :
    (RingOf b c p.p U r →ₐ[L] A) ≃
      {Y : Matrix S J A // ∀ i, VanishingMinors (r i + 1) (graphProjection p q c (d i) Y)} :=
  (pointsEquiv b c p.p U r A).trans ((normalizedPoints p U r A).trans
    ((graphEquiv p q c A).subtypeEquiv (relations_iff_graph p q c U r d)))

/-- Extraction of an entry from an algebra point. -/
theorem chartGraphEquiv_apply (f : RingOf b c p.p U r →ₐ[L] A) (s : S) (j : J) :
    (chartGraphEquiv p q c U r d b A f).val s j =
      f (universal b c p.p U r ((q.coord s).comp p.off) (c j)) := rfl

/-- A change of coefficient algebra acts entrywise on the graph matrix. -/
theorem chartGraphEquiv_natural (f : RingOf b c p.p U r →ₐ[L] A) (g : A →ₐ[L] B) :
    (chartGraphEquiv p q c U r d b B (g.comp f)).val =
      (chartGraphEquiv p q c U r d b A f).val.map g := rfl

/-- The inverse specializes the universal entries to the graph columns. -/
theorem chartGraphEquiv_symm_apply
    (Y : {Y : Matrix S J A // ∀ i, VanishingMinors (r i + 1) (graphProjection p q c (d i) Y)})
    (φ : Dual L V) (j : J) :
    (chartGraphEquiv p q c U r d b A).symm Y (universal b c p.p U r φ (c j)) =
      algebraMap L A (φ (c j)) + ∑ s, algebraMap L A (φ (q s)) * Y.val s j := by
  let M := (graphEquiv p q c A).symm Y.val
  have hm : Relations p.p U r M.val := by
    rw [relations_iff_graph p q c U r d M]
    simp only [M, Equiv.apply_symm_apply]
    exact Y.property
  change descend b c p.p U r hm (universal b c p.p U r φ (c j)) = _
  rw [descend_apply]
  exact graphEquiv_symm_apply p q c Y.val φ j

variable [Fintype J] [DecidableEq J]

/-- Equivalently, the points are the submodules in the graph open satisfying
ordinary minors on their normalized columns. -/
def chartPlaneEquiv (A : Type*) [CommRing A] [Algebra L A] :
    (RingOf b c p.p U r →ₐ[L] A) ≃
      {G : OpenPlane J S A // ∀ i, VanishingMinors (r i + 1)
        (quotientMatrix p q c (d i) A * planeColumns G)} := by
  refine (chartGraphEquiv p q c U r d b A).trans ((graphPlaneEquiv J S A).subtypeEquiv ?_)
  intro Y
  change _ ↔ ∀ i, VanishingMinors (r i + 1)
    (quotientMatrix p q c (d i) A * planeColumns (graphPlane Y))
  simp only [graphProjection_eq_mul, planeColumns_graphPlane]

/-- On actual submodules, changing coefficient algebra gives the span
of the images of the vectors under entrywise application of the map. -/
theorem chartPlaneEquiv_natural (f : RingOf b c p.p U r →ₐ[L] A) (g : A →ₐ[L] B) :
    (chartPlaneEquiv p q c U r d b B (g.comp f)).val.val =
      Submodule.span B ((fun v : J ⊕ S → A ↦ g ∘ v) ''
        ((chartPlaneEquiv p q c U r d b A f).val.val : Set (J ⊕ S → A))) :=
  graphPlane_map (chartGraphEquiv p q c U r d b A f).val g.toRingHom

end ThreePlane.Affine
