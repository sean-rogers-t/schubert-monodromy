module

public import Schubert.GlobalPlane
public import ThreeBridge.Normalize

/-!
# From quotient-rank Grassmannian points to split submodules

The original atlas uses the product of two coordinate modules and indexes
the Grassmannian by quotient rank. With an empty second block, the first
projection is an isomorphism. Over a finite-type algebra over an
algebraically closed field, the ranks of the images on field-valued
points detect the quotient rank at every prime.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Grass

open Module Schubert.Descent ThreePlane.Affine

variable {A B L : Type*} [CommRing A] [CommRing B] [Field L] [Algebra L A]
    {n k m : ℕ}

/-- Forget the empty second block of the atlas coordinates. -/
def raw (P : Plane A (Fin n) (Fin 0) m) : Submodule A (Fin n → A) :=
  P.toSubmodule.map (LinearMap.fst A (Fin n → A) (Fin 0 → A))

private def dropEmpty (A : Type*) [CommRing A] (n : ℕ) :
    ((Fin n → A) × (Fin 0 → A)) ≃ₗ[A] (Fin n → A) :=
  LinearEquiv.prodUnique

theorem raw_injective :
    Function.Injective (raw (A := A) (n := n) (m := m)) := by
  intro P Q he
  apply Grassmannian.ext
  exact (Submodule.orderIsoMapComap (dropEmpty A n)).injective he

private theorem drop_span (φ : A →+* B)
    (N : Submodule A ((Fin n → A) × (Fin 0 → A))) :
    (Submodule.span B (mapAmbient (α := Fin n) (β := Fin 0) φ '' (N : Set _))).map
      (LinearMap.fst B (Fin n → B) (Fin 0 → B)) =
      Submodule.span B ((fun v : Fin n → A ↦ φ ∘ v) ''
        (N.map (LinearMap.fst A (Fin n → A) (Fin 0 → A)) : Set (Fin n → A))) := by
  rw [Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
  rfl

/-- The atlas pullback agrees with extending the submodule by the span
of its vectors, including for nonflat coefficient maps. -/
theorem raw_map (φ : A →+* B) (P : Plane A (Fin n) (Fin 0) m) :
    raw (mapPlane φ P) =
      Submodule.span B ((fun v : Fin n → A ↦ φ ∘ v) '' (raw P : Set (Fin n → A))) :=
  drop_span φ P.toSubmodule

/-- The quotient of a projective module is projective exactly when the
given submodule admits a complement. -/
private theorem quotient_projective_iff {M : Type*} [AddCommGroup M] [Module A M]
    [Module.Projective A M] (N : Submodule A M) :
    Module.Projective A (M ⧸ N) ↔ ∃ N', IsCompl N N' := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := N.mkQ.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr N.mkQ_surjective)
    let e := LinearMap.id - g.comp N.mkQ
    have he : LinearMap.IsProj N e := by
      constructor
      · intro x
        apply (Submodule.Quotient.mk_eq_zero N).mp
        change N.mkQ (x - g (N.mkQ x)) = 0
        rw [map_sub, sub_eq_zero]
        exact (LinearMap.congr_fun hg _).symm
      · intro x hx
        change x - g (N.mkQ x) = x
        rw [N.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr hx, map_zero, sub_zero]
    exact ⟨_, he.isCompl⟩
  · rintro ⟨N', hc⟩
    have : Module.Projective A N' := Module.Projective.of_split N'.subtype
      (N'.projectionOnto N hc.symm)
      (LinearMap.ext fun x ↦ Submodule.projectionOnto_apply_left hc.symm x)
    exact Module.Projective.of_equiv (N.quotientEquivOfIsCompl N' hc).symm

private theorem projective_iff_drop_split
    (N : Submodule A ((Fin n → A) × (Fin 0 → A))) :
    Module.Projective A (((Fin n → A) × (Fin 0 → A)) ⧸ N) ↔
      ∃ W', IsCompl (N.map (LinearMap.fst A (Fin n → A) (Fin 0 → A))) W' := by
  rw [quotient_projective_iff]
  let e := Submodule.orderIsoMapComap (dropEmpty A n)
  constructor
  · rintro ⟨N', hc⟩
    exact ⟨e N', e.isCompl_iff.mp hc⟩
  · rintro ⟨W', hc⟩
    exact ⟨e.symm W', e.isCompl_iff.mpr (by rw [e.apply_symm_apply]; exact hc)⟩

theorem raw_split (P : Plane A (Fin n) (Fin 0) m) :
    ∃ W', IsCompl (raw P) W' :=
  (projective_iff_drop_split P.toSubmodule).mp P.projective_quotient

/-- Dimensions of the image and of the specialized quotient add up to n.
The latter equals the rank at the kernel of the point. -/
private theorem fiber_add_rank
    (N : Submodule A ((Fin n → A) × (Fin 0 → A)))
    [Module.Projective A (((Fin n → A) × (Fin 0 → A)) ⧸ N)] (φ : A →ₐ[L] L) :
    finrank L (fiberPlane (N.map (LinearMap.fst A (Fin n → A) (Fin 0 → A))) φ) +
      rankAtStalk (R := A) (((Fin n → A) × (Fin 0 → A)) ⧸ N)
        (PrimeSpectrum.comap φ.toRingHom ⟨⊥, inferInstance⟩) = n := by
  let : Algebra A L := φ.toRingHom.toAlgebra
  let N' := Submodule.span L
    (mapAmbient (α := Fin n) (β := Fin 0) φ.toRingHom '' (N : Set _))
  have hN' : finrank L (fiberPlane
      (N.map (LinearMap.fst A (Fin n → A) (Fin 0 → A))) φ) = finrank L N' := by
    exact (congrArg (fun T : Submodule L (Fin n → L) ↦ finrank L T)
      (drop_span φ.toRingHom N).symm).trans ((dropEmpty L n).finrank_map_eq N')
  have hr := rankAtStalk_baseChange (R := A) (M := ((Fin n → A) × (Fin 0 → A)) ⧸ N)
    (⟨⊥, inferInstance⟩ : PrimeSpectrum L)
  rw [← rankAtStalk_eq_of_equiv (ambientQuotient L N), rankAtStalk_eq_finrank_of_free] at hr
  change finrank L (((Fin n → L) × (Fin 0 → L)) ⧸ N') =
    rankAtStalk (R := A) (((Fin n → A) × (Fin 0 → A)) ⧸ N)
      (PrimeSpectrum.comap φ.toRingHom ⟨⊥, inferInstance⟩) at hr
  rw [hN', ← hr, add_comm, Submodule.finrank_quotient_add_finrank,
    (dropEmpty L n).finrank_eq, finrank_pi, Fintype.card_fin]

theorem raw_rank (hn : n = k + m) (P : Plane A (Fin n) (Fin 0) m) (φ : A →ₐ[L] L) :
    finrank L (fiberPlane (raw P) φ) = k := by
  have hr := fiber_add_rank P.toSubmodule φ
  rw [P.rankAtStalk_eq] at hr
  exact Nat.add_right_cancel (hr.trans hn)

/-- Every prime lies under the kernel of a rational point. A finite
projective quotient has the same rank at both primes. -/
theorem raw_iff (L : Type*) [Field L] [IsAlgClosed L] [Algebra L A]
    [Algebra.FiniteType L A] (hn : n = k + m) (W : Submodule A (Fin n → A)) :
    (∃ P : Plane A (Fin n) (Fin 0) m, raw P = W) ↔
      (∃ W', IsCompl W W') ∧ (∀ φ : A →ₐ[L] L, finrank L (fiberPlane W φ) = k) := by
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨raw_split P, raw_rank hn P⟩
  obtain ⟨N, rfl⟩ := (Submodule.orderIsoMapComap (dropEmpty A n)).surjective W
  rintro ⟨hs, hr⟩
  have hproj := (projective_iff_drop_split N).mpr hs
  refine ⟨⟨N, inferInstance, hproj, ?_⟩, rfl⟩
  intro p
  obtain ⟨φ, hp⟩ := Cover.exists_augmentation_over (Ω := L) p.asIdeal p.isPrime.ne_top
  have hle : p ≤ PrimeSpectrum.comap φ.toRingHom ⟨⊥, inferInstance⟩ := hp
  rw [rankAtStalk_eq_of_le_of_finite_of_flat _ hle]
  apply Nat.add_left_cancel (n := k)
  rw [← hn, ← hr φ]
  exact fiber_add_rank N φ

/-- All split submodules of the expected fiber dimension correspond to
Grassmannian points of the complementary quotient rank. -/
def raw_equiv (L A : Type*) [Field L] [IsAlgClosed L] [CommRing A] [Algebra L A]
    [Algebra.FiniteType L A] (hn : n = k + m) :
    Plane A (Fin n) (Fin 0) m ≃
      {W : Submodule A (Fin n → A) //
        (∃ W', IsCompl W W') ∧ ∀ φ : A →ₐ[L] L, finrank L (fiberPlane W φ) = k} :=
  Equiv.ofBijective (fun P ↦ ⟨raw P, raw_split P, raw_rank hn P⟩)
    ⟨fun _ _ he ↦ raw_injective (congrArg Subtype.val he), by
      intro W
      obtain ⟨P, hP⟩ := (raw_iff L hn W.val).mpr W.property
      exact ⟨P, Subtype.ext hP⟩⟩

end ThreePlane.Grass
