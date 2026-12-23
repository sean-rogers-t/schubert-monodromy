module

public import ThreeBridge.Incidence

/-!
# Equality between the full determinantal functor and the chart

After the projection has been proved invertible, the rank tests on
all vectors of a summand are exactly the equations on its graph matrix.
The comparison is natural over finite-type algebras, with nilpotents.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open Module ThreePlane.Affine ThreePlane.Frame

variable {L V I J S τ : Type*} [Field L] [AddCommGroup V] [Module L V]
    {H : Submodule L V} {A B : Type*} [CommRing A] [CommRing B] [Algebra L A] [Algebra L B]
    [Fintype J] [Fintype S]
    (p : Retraction H) (q : Basis S L p.p.ker) (c : Basis J L H)

variable (U : τ → Submodule L V) (r : τ → ℕ)
    [DecidableEq J]

theorem cuts_graph [FiniteDimensional L V] (Y : Matrix S J A) :
    Cuts p q c U r (graphPlane Y).val ↔
    Relations p.p U r ((graphEquiv p q c A).symm Y).val := by
  let M := (graphEquiv p q c A).symm Y
  constructor
  · intro h
    refine ⟨M.property, ?_⟩
    intro i
    let d := finBasis L (V ⧸ U i)
    apply (projectedArray_minors_iff d c M.val).mp
    intro a b
    let φ (l : Fin (r i+1)) := (d.coord (a l)).comp (U i).mkQ
    have hf (l) : φ l ∈ (U i).dualAnnihilator := by
      rw [← span_quotientJet_rows d]
      exact Submodule.subset_span ⟨a l, rfl⟩
    let x (l : Fin (r i+1)) : (graphPlane Y).val :=
      ⟨(graphColumns Y).col (b l), Pi.single (b l) 1, Matrix.mulVec_single_one _ _⟩
    have eq : (projectedArray d c M.val).submatrix a b =
        Matrix.of fun u v => read p q c (φ u) A (x v) := by
      ext u v
      exact (read_column p q c (φ u) Y (b v)).symm
    rw [eq]
    exact h i φ hf x
  intro h i φ hφ x
  let t := (graphColumns Y).col
  let D := (J ⊕ S) → A
  let s (l : Fin (r i+1)) := read p q c (φ l) A
  let ev : Dual A D →ₗ[A] D →ₗ[A] A := LinearMap.id
  have hd : VanishingMinors (r i+1) (Matrix.of fun a b => ev (s a) (t b)) := by
    intro a b
    have eq : (Matrix.of fun u v => ev (s u) (t v)).submatrix a b =
        Matrix.of fun u v => M.val (φ (a u)) (c (b v)) := by
      ext u v
      exact read_column p q c (φ (a u)) Y (b v)
    rw [eq]
    exact h.2 i (fun u => φ (a u)) (fun u => hφ (a u)) (fun v => c (b v))
  refine hd.of_spans s (fun j => (x j).val)
    (fun i => Submodule.subset_span ⟨i, rfl⟩) ?_
  intro j
  have hx : (x j).val ∈ (graphColumns Y).mulVecLin.range := (x j).property
  rw [Matrix.range_mulVecLin] at hx
  exact hx

omit [Fintype J] [Fintype S] [DecidableEq J] in
theorem split_open (W : OpenPlane J S A) : ∃ W', IsCompl W.val W' := by
  let e := LinearEquiv.ofBijective ((front J S A).domRestrict W.val) W.property
  let g : ((J ⊕ S) → A) →ₗ[A] W.val := e.symm.toLinearMap.comp (front J S A)
  exact ⟨g.ker, LinearMap.isCompl_of_proj (fun x => e.symm_apply_apply x)⟩

omit [Fintype S] in
theorem graph_rank (Y : Matrix S J A) (f : A →ₐ[L] L) :
    finrank L (fiberPlane (graphPlane Y).val f) = Fintype.card J := by
  have eq : fiberPlane (graphPlane Y).val f = (graphPlane (Y.map f)).val :=
    (graphPlane_map Y f.toRingHom).symm
  rw [eq]
  let W := graphPlane (Y.map f)
  let e := LinearEquiv.ofBijective ((front J S L).domRestrict W.val) W.property
  exact e.finrank_eq.trans (by simp)

variable [FiniteDimensional L V]

def graphsIntoIncidence (A : Type*) [CommRing A] [Algebra L A] :
    {Y : Matrix S J A // Cuts p q c U r (graphPlane Y).val} → Incidence p q c U r A :=
  fun Y => ⟨(graphPlane Y.val).val, split_open _, graph_rank Y.val, Y.property⟩

omit [FiniteDimensional L V] in
theorem graphs_injective :
    Function.Injective (graphsIntoIncidence p q c U r A) := by
  intro Y Z h
  apply Subtype.ext
  apply (graphPlaneEquiv J S A).injective
  have hv := congrArg Subtype.val h
  exact Subtype.ext hv

variable (common : ∀ P : Submodule L V, finrank L P = Fintype.card J →
    (∀ i, finrank L (P.map (U i).mkQ) ≤ r i) → Disjoint P (LinearMap.ker p.p))

include common in
theorem graphs_surjective [IsAlgClosed L] [Algebra.FiniteType L A] :
    Function.Surjective (graphsIntoIncidence p q c U r A) := by
  intro W
  let U' : OpenPlane J S A := ⟨W.val, front_incidence p q c U r common W⟩
  obtain ⟨Y,hY⟩ := (graphPlaneEquiv J S A).surjective U'
  have eq : (graphPlane Y).val = W.val := congrArg Subtype.val hY
  exact ⟨⟨Y, eq.symm ▸ W.property.2.2⟩, Subtype.ext eq⟩

variable (b : Basis I L (Dual L V))

def matrixCuts (A : Type*) [CommRing A] [Algebra L A] :
    (RingOf b c p.p U r →ₐ[L] A) ≃ {Y : Matrix S J A // Cuts p q c U r (graphPlane Y).val} := by
  refine (pointsEquiv b c p.p U r A).trans ((normalizedPoints p U r A).trans
    ((graphEquiv p q c A).subtypeEquiv ?_))
  intro M
  rw [cuts_graph, Equiv.symm_apply_apply]

variable [IsAlgClosed L]

/-- The full incidence on any finite-type coefficient algebra. -/
def allPlanes (common : ∀ P : Submodule L V, finrank L P = Fintype.card J →
    (∀ i, finrank L (P.map (U i).mkQ) ≤ r i) → Disjoint P (LinearMap.ker p.p))
    (A : Type*) [CommRing A] [Algebra L A] [Algebra.FiniteType L A] :
    (RingOf b c p.p U r →ₐ[L] A) ≃ Incidence p q c U r A :=
  (matrixCuts p q c U r b A).trans (Equiv.ofBijective _ ⟨graphs_injective p q c U r,
    graphs_surjective p q c U r common⟩)

include common in
theorem allPlanes_natural [Algebra.FiniteType L A] [Algebra.FiniteType L B]
    (f : RingOf b c p.p U r →ₐ[L] A) (g : A →ₐ[L] B) :
    (allPlanes p q c U r b common B (g.comp f)).val =
      Submodule.span B ((fun v : J ⊕ S → A ↦ g ∘ v) ''
        ((allPlanes p q c U r b common A f).val : Set (J ⊕ S → A))) :=
  graphPlane_map (matrixCuts p q c U r b A f).val g.toRingHom

end ThreePlane.Bridge
