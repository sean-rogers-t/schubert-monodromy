module

public import ThreePlane.AffinePoint

/-!
# A finite chart cover of the Grassmannian

Coordinate projections indexed by embeddings of k indices into an
ambient basis suffice. Each has an explicit section and gives a
retraction onto the corresponding coordinate k-plane.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Affine

open Module

variable {F V I : Type*} [Field F] [AddCommGroup V] [Module F V]
  {k : ℕ}

/-- Restrict the coordinates of the ambient basis to the selected rows. -/
def coordinateRows (b : Basis I F V) (j : Fin k ↪ I) : V →ₗ[F] (Fin k → F) :=
  LinearMap.pi fun i => b.coord (j i)

/-- Insert a column on the selected axes with all other entries zero. -/
def coordinateSection (b : Basis I F V) (j : Fin k ↪ I) : (Fin k → F) →ₗ[F] V :=
  (Pi.basisFun F (Fin k)).constr F fun i => b (j i)

theorem coordinate_leftInverse (b : Basis I F V) (j : Fin k ↪ I) :
    Function.LeftInverse (coordinateRows b j) (coordinateSection b j) := by
  classical
  have hc : (coordinateRows b j).comp (coordinateSection b j) = LinearMap.id := by
    apply (Pi.basisFun F (Fin k)).ext
    intro i
    rw [LinearMap.comp_apply, coordinateSection, Basis.constr_basis, LinearMap.id_apply]
    funext a
    change b.coord (j a) (b (j i)) = _
    simp only [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, Pi.basisFun_apply,
      Pi.single_apply, j.injective.eq_iff]
  exact fun x => LinearMap.congr_fun hc x

/-- The coordinate k-plane used as a fixed chart domain. -/
def coordinatePlane (b : Basis I F V) (j : Fin k ↪ I) : Submodule F V :=
  (coordinateSection b j).range

theorem coordinatePlane_finrank (b : Basis I F V) (j : Fin k ↪ I) :
    finrank F (coordinatePlane b j) = k := by
  rw [coordinatePlane, LinearMap.finrank_range_of_inj (coordinate_leftInverse b j).injective,
    finrank_pi, Fintype.card_fin]

/-- A fixed retraction onto the coordinate k-plane, independent of the point
at which the chart will be used. -/
def coordinateRetraction (b : Basis I F V) (j : Fin k ↪ I) :
    Retraction (coordinatePlane b j) where
  p := (coordinateSection b j).comp (coordinateRows b j)
  fixes := by
    rintro _ ⟨v, rfl⟩
    exact congrArg (coordinateSection b j) (coordinate_leftInverse b j v)
  lands := fun x => (coordinateSection b j).mem_range_self (coordinateRows b j x)

variable [FiniteDimensional F V]

/-- Select k coordinate rows restricting to a basis of the dual of H. -/
theorem exists_coordinateRows (b : Basis I F V) (H : Submodule F V)
    (h : finrank F H = k) :
    ∃ j : Fin k ↪ I, Function.Injective ((coordinateRows b j).domRestrict H) := by
  classical
  let r : I → Dual F H := fun i => (b.coord i).domRestrict H
  have hspan : Submodule.span F (Set.range r) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro x hx
    by_contra! hzero
    apply hx
    apply Subtype.ext
    apply b.ext_elem
    intro i
    change b.repr x.val i = b.repr 0 i
    rw [map_zero]
    exact hzero (r i) (Set.mem_range_self _)
  let B := Basis.ofSpan hspan.ge
  let e := B.indexEquiv (finBasisOfFinrankEq F (Dual F H) (Subspace.dual_finrank_eq.trans h))
  let C := B.reindex e
  have hC : Set.range C ⊆ Set.range r := by
    rw [show C = B.reindex e from rfl, Basis.range_reindex]
    exact Basis.ofSpan_subset hspan.ge
  choose j hj using fun i => hC (Set.mem_range_self i)
  have hi : Function.Injective j := by
    intro a c hac
    apply C.injective
    rw [← hj, ← hj, hac]
  refine ⟨⟨j, hi⟩, ?_⟩
  intro x y hxy
  apply (evalEquiv F H).injective
  apply C.ext
  intro i
  rw [← hj i]
  exact congrFun hxy i

theorem exists_coordinateRetraction (b : Basis I F V) (H : Submodule F V)
    (h : finrank F H = k) :
    ∃ j : Fin k ↪ I, Function.Injective ((coordinateRetraction b j).p.domRestrict H) := by
  obtain ⟨j, hj⟩ := exists_coordinateRows b H h
  exact ⟨j, (coordinate_leftInverse b j).injective.comp hj⟩

/-- A finite family of row maps covering all k-planes. -/
theorem exists_finite_coordinateRows (F V : Type*) [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (k : ℕ) :
    ∃ S : Finset (V →ₗ[F] (Fin k → F)), ∀ H : Submodule F V, finrank F H = k →
      ∃ f ∈ S, Function.Injective (f.domRestrict H) := by
  classical
  let b := finBasis F V
  refine ⟨Finset.univ.image (coordinateRows (k := k) b), ?_⟩
  intro H hH
  obtain ⟨j, hj⟩ := exists_coordinateRows b H hH
  exact ⟨_, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, hj⟩

/-- A finite family of actual retractions onto fixed k-dimensional spaces.
For each k-plane, some retraction is injective on that plane. -/
theorem exists_finite_retractions (F V : Type*) [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (k : ℕ) :
    ∃ S : Finset (Σ W : Submodule F V, Retraction W),
      (∀ z ∈ S, finrank F z.1 = k) ∧ ∀ H : Submodule F V, finrank F H = k →
        ∃ z ∈ S, Function.Injective (z.2.p.domRestrict H) := by
  classical
  let b := finBasis F V
  let chart : (Fin k ↪ Fin (finrank F V)) → Σ W : Submodule F V, Retraction W :=
    fun j => ⟨coordinatePlane b j, coordinateRetraction b j⟩
  refine ⟨Finset.univ.image chart, ?_, ?_⟩
  · intro z hz
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
    exact coordinatePlane_finrank b j
  · intro H hH
    obtain ⟨j, hj⟩ := exists_coordinateRetraction b H hH
    exact ⟨_, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, hj⟩

/-- To prove finiteness of a set of k-planes it suffices to prove finiteness
in each graph chart where a fixed row map is injective. -/
theorem finite_of_row_charts {S : Set (Submodule F V)} (hd : ∀ H ∈ S, finrank F H = k)
    (h : ∀ f : V →ₗ[F] (Fin k → F), {H ∈ S | Function.Injective (f.domRestrict H)}.Finite) :
    S.Finite := by
  obtain ⟨T, hT⟩ := exists_finite_coordinateRows F V k
  refine (T.finite_toSet.biUnion (fun f _ => h f)).subset ?_
  intro H hH
  obtain ⟨f, hf, hi⟩ := hT H (hd H hH)
  exact Set.mem_iUnion.mpr ⟨f, Set.mem_iUnion.mpr ⟨hf, hH, hi⟩⟩

/-- The analogous reduction with a base plane and retraction. -/
theorem finite_of_retraction_charts {S : Set (Submodule F V)} (hd : ∀ H ∈ S, finrank F H = k)
    (h : ∀ W : Submodule F V, finrank F W = k → ∀ p : Retraction W,
      {H ∈ S | Function.Injective (p.p.domRestrict H)}.Finite) : S.Finite := by
  obtain ⟨T, hdim, hT⟩ := exists_finite_retractions F V k
  refine (T.finite_toSet.biUnion (fun z hz => h z.1 (hdim z hz) z.2)).subset ?_
  intro H hH
  obtain ⟨z, hz, hi⟩ := hT H (hd H hH)
  exact Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨hz, hH, hi⟩⟩

end ThreePlane.Affine
