module

public import ThreeBridge.AmbientBasis

/-!
# The Schubert incidence in the original ambient coordinates

The functor uses every direct summand of Aⁿ of the required rank on the
rational fibers and tests the minors in A. Over a finite-type algebra over
an algebraically closed field the rank tests suffice. The equivalence
with splitting coordinates is valid over arbitrary coefficient algebras.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open Module ThreePlane.Affine ThreePlane.Frame

variable {L A B I J S ι τ : Type*} [Field L] [CommRing A] [CommRing B]
  [Algebra L A] [Algebra L B] {n m k : ℕ}

/-- Ordinary minors in a fixed ambient basis. The entries in A pair the
constant linear functionals with arbitrary vectors of the summand. -/
def AmbientCuts (U : τ → Submodule L (Fin n → L)) (r : τ → ℕ)
    (W : Submodule A (Fin n → A)) : Prop :=
  ∀ t, ∀ φ : Fin (r t + 1) → Dual L (Fin n → L),
    (∀ i, φ i ∈ (U t).dualAnnihilator) → ∀ x : Fin (r t + 1) → W,
      (Matrix.of fun i j => ambientRead (φ i) A (x j)).det = 0

/-- No marked point, complement, or chart basis occurs in these data. -/
def Ambient (g : ι → Frame L (Fin n)) (a : ι → Fin k → ℕ) (m : ℕ)
    (A : Type*) [CommRing A] [Algebra L A] :=
  {W : Submodule A (Fin n → A) //
    (∃ W', IsCompl W W') ∧ (∀ f : A →ₐ[L] L, finrank L (fiberPlane W f) = k) ∧
    AmbientCuts (Solution.subspaces g a m) (Solution.bound k) W}

variable [Fintype J] [Fintype S] {H : Submodule L (Fin n → L)}
    {g : ι → Frame L (Fin n)} {a : ι → Fin k → ℕ}
    (h : Solution g a m H)
    (p : Retraction H) (q : Basis S L p.p.ker) (c : Basis J L H)

theorem ambientCuts_iff (U : τ → Submodule L (Fin n → L)) (r : τ → ℕ)
    (W : Submodule A ((J ⊕ S) → A)) :
    Cuts p q c U r W ↔ AmbientCuts U r (W.map (synthA p q c A)) := by
  constructor
  · intro hw t φ hφ x
    have lift (j : Fin (r t + 1)) := Submodule.mem_map.mp (x j).property
    choose y hy ey using lift
    have he : (Matrix.of fun i j => ambientRead (φ i) A (x j)) =
        Matrix.of fun i j => read p q c (φ i) A (y j) := by
      ext i j
      rw [Matrix.of_apply, Matrix.of_apply, ← ey, ambientRead_synthA]
    rw [he]
    exact hw t φ hφ (fun j => ⟨y j, hy j⟩)
  · intro hw t φ hφ x
    have he : (Matrix.of fun i j => read p q c (φ i) A (x j)) =
        Matrix.of fun i j => ambientRead (φ i) A (synthA p q c A (x j)) := by
      ext i j
      rw [Matrix.of_apply, Matrix.of_apply, ambientRead_synthA]
    rw [he]
    exact hw t φ hφ (fun j => ⟨_, Submodule.mem_map_of_mem (x j).property⟩)

/-- Synthesis identifies all incidence planes in the two coordinate systems. -/
def incidenceEquivAmbient (h : Solution g a m H) (p : Retraction H)
    (q : Basis S L p.p.ker) (c : Basis J L H) (A : Type*) [CommRing A] [Algebra L A] :
    Incidence p q c (Solution.subspaces g a m) (Solution.bound k) A ≃ Ambient g a m A := by
  refine (Submodule.orderIsoMapComap (synthEquiv p q c A)).toEquiv.subtypeEquiv ?_
  intro W
  change _ ↔ (∃ V, IsCompl (W.map (synthA p q c A)) V) ∧
    (∀ f : A →ₐ[L] L, finrank L (fiberPlane (W.map (synthA p q c A)) f) = k) ∧
    AmbientCuts (Solution.subspaces g a m) (Solution.bound k) (W.map (synthA p q c A))
  have hj : Fintype.card J = k := (finrank_eq_card_basis c).symm.trans h.1
  simp only [← synthA_split, synthA_fiber, hj, ambientCuts_iff]

theorem incidenceEquivAmbient_apply
    (W : Incidence p q c (Solution.subspaces g a m) (Solution.bound k) A) :
    (incidenceEquivAmbient h p q c A W).val = W.val.map (synthA p q c A) := rfl

/-- Compatibility in both directions with the span of all images of vectors.
No flatness condition on f is needed. -/
theorem incidenceEquivAmbient_natural
    (W : Incidence p q c (Solution.subspaces g a m) (Solution.bound k) A)
    (V : Incidence p q c (Solution.subspaces g a m) (Solution.bound k) B)
    (f : A →ₐ[L] B) :
    V.val = Submodule.span B ((fun x : J ⊕ S → A => f ∘ x) '' (W.val : Set (J ⊕ S → A))) ↔
      (incidenceEquivAmbient h p q c B V).val = Submodule.span B
        ((fun y : Fin n → A => f ∘ y) '' ((incidenceEquivAmbient h p q c A W).val :
          Set (Fin n → A))) := by
  rw [incidenceEquivAmbient_apply, incidenceEquivAmbient_apply, ← synthA_span]
  exact (Submodule.orderIsoMapComap (synthEquiv p q c B)).injective.eq_iff.symm

theorem incidenceEquivAmbient_symm_natural
    (W : Ambient g a m A) (V : Ambient g a m B) (f : A →ₐ[L] B) :
    ((incidenceEquivAmbient h p q c B).symm V).val =
      Submodule.span B ((fun x : J ⊕ S → A => f ∘ x) ''
        (((incidenceEquivAmbient h p q c A).symm W).val : Set (J ⊕ S → A))) ↔
      V.val = Submodule.span B ((fun y : Fin n → A => f ∘ y) '' (W.val : Set (Fin n → A))) := by
  simpa only [Equiv.apply_symm_apply] using
    incidenceEquivAmbient_natural h p q c ((incidenceEquivAmbient h p q c A).symm W)
      ((incidenceEquivAmbient h p q c B).symm V) f

end ThreePlane.Bridge

