module

public import ThreeBridge.Coordinates
public import ThreeBridge.Normalize

/-!
# The full incidence functor over an algebraically closed field

An A-point is a split submodule of the ambient space, with the prescribed
rank on the fibers and the determinantal tests in A itself. A is of finite
type over L. Tests at rational points detect constant rank for a summand.
No common complement or chart hypothesis occurs in the definition.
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

/-- Test the (r+1)-minors on arbitrary columns of the summand. -/
def Cuts (W : Submodule A ((J ⊕ S) → A)) : Prop :=
  ∀ i, ∀ φ : Fin (r i + 1) → Dual L V, (∀ z, φ z ∈ (U i).dualAnnihilator) →
    ∀ x : Fin (r i + 1) → W, (Matrix.of fun a b => read p q c (φ a) A (x b)).det = 0

/-- Full unmarked incidence in a fixed ambient basis. -/
def Incidence (A : Type*) [CommRing A] [Algebra L A] :=
  {W : Submodule A ((J ⊕ S) → A) //
    (∃ W', IsCompl W W') ∧ (∀ f : A →ₐ[L] L, finrank L (fiberPlane W f) = Fintype.card J) ∧
    Cuts p q c U r W}

theorem cuts_specialize {W : Submodule A ((J ⊕ S) → A)} (h : Cuts p q c U r W)
    (f : A →ₐ[L] L) : Cuts p q c U r (fiberPlane W f) := by
  intro i φ hφ x
  have lift (j : Fin (r i + 1)) := (mem_fiberPlane_iff W f (x j)).mp (x j).property
  choose y hy ey using lift
  have he : (Matrix.of fun a b => read p q c (φ a) L (x b)) =
      (Matrix.of fun a b => read p q c (φ a) A (y b)).map f := by
    ext a b
    simp only [Matrix.of_apply, Matrix.map_apply, ← ey b, read_map]
  rw [he]
  have eq := congrArg f (h i φ hφ (fun j => ⟨y j,hy j⟩))
  rw [f.map_det, map_zero] at eq
  exact eq

theorem rank_of_cuts [FiniteDimensional L V] {W : Submodule L ((J ⊕ S) → L)}
    (h : Cuts p q c U r W) (i : τ) :
    finrank L ((W.map (synth p q c)).map (U i).mkQ) ≤ r i := by
  refine rank_of_determinants ?_
  intro φ hφ u
  have lift (j : Fin (r i + 1)) := Submodule.mem_map.mp (u j).property
  choose y hy ey using lift
  have he : (Matrix.of fun a b => φ a (u b)) =
      Matrix.of fun a b => read p q c (φ a) L (y b) := by
    ext a b
    rw [Matrix.of_apply, Matrix.of_apply, read_field, ey]
  rw [he]
  exact h i φ hφ (fun b => ⟨y b, hy b⟩)

theorem front_special [FiniteDimensional L V]
    (common : ∀ P : Submodule L V, finrank L P = Fintype.card J →
      (∀ i, finrank L (P.map (U i).mkQ) ≤ r i) → Disjoint P (LinearMap.ker p.p))
    (W : Incidence p q c U r A) (f : A →ₐ[L] L) :
    Function.Bijective ((front J S L).domRestrict (fiberPlane W.val f)) := by
  let T := fiberPlane W.val f
  let e := LinearEquiv.ofBijective (synth p q c) ⟨synth_inj p q c, synth_surj p q c⟩
  have dim : finrank L (T.map (synth p q c)) = Fintype.card J :=
    (e.finrank_map_eq T).trans (W.property.2.1 f)
  have hdis := common _ dim (rank_of_cuts p q c U r
    (cuts_specialize p q c U r W.property.2.2 f))
  have inj : Function.Injective ((front J S L).domRestrict T) := by
    intro x y hxy
    apply Subtype.ext
    apply synth_inj p q c
    apply sub_eq_zero.mp
    apply Submodule.disjoint_def.mp hdis
    · rw [← map_sub]
      exact Submodule.mem_map_of_mem (T.sub_mem x.property y.property)
    rw [LinearMap.mem_ker, map_sub, proj_synth, proj_synth]
    change front J S L x = front J S L y at hxy
    rw [hxy, sub_self]
  have rank : finrank L T = finrank L (J → L) := by
    simp [show finrank L T = Fintype.card J from W.property.2.1 f]
  exact ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mp inj⟩

theorem front_incidence [FiniteDimensional L V] [IsAlgClosed L] [Algebra.FiniteType L A]
    (common : ∀ P : Submodule L V, finrank L P = Fintype.card J →
      (∀ i, finrank L (P.map (U i).mkQ) ≤ r i) → Disjoint P (LinearMap.ker p.p))
    (W : Incidence p q c U r A) :
    Function.Bijective ((front J S A).domRestrict W.val) :=
  front_bijective_of_fibers W.val W.property.1 (front_special p q c U r common W)

end ThreePlane.Bridge
