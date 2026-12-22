module

public import Schubert.Residue

@[expose] public section

/-!
# Scalar extension of the submodules in the incidence charts

For a ring homomorphism the mapped vectors generate the extended
submodule. This holds for a graph and for the range of any input frame
because the images of the coefficients contain the standard basis.
-/

namespace Schubert.Descent
open Matrix FrameMap GrassGraph GrassIncidence

variable {R S α β ι : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {d : ι → ℕ}

/-- Extension of an embedded submodule along a ring homomorphism. -/
def Extends (N : Submodule R ((α → R) × (β → R)))
    (M : Submodule S ((α → S) × (β → S))) : Prop :=
  Submodule.span S (mapAmbient (α := α) (β := β) φ '' (N : Set _)) = M

/-- A change of coefficients that spans the new domain gives scalar
extension of the ranges of two compatible parametrizations. -/
theorem extends_range {D E : Type*} [AddCommGroup D] [Module R D]
    [AddCommGroup E] [Module S E] (f : D →ₗ[R] ((α → R) × (β → R)))
    (g : E →ₗ[S] ((α → S) × (β → S))) (u : D → E)
    (span : Submodule.span S (Set.range u) = ⊤)
    (comm : ∀ x, mapAmbient φ (f x) = g (u x)) :
    Extends φ (LinearMap.range f) (LinearMap.range g) := by
  have eq : mapAmbient φ ∘ f = g ∘ u := funext comm
  rw [Extends, LinearMap.coe_range, ← Set.range_comp, eq, Set.range_comp,
    ← Submodule.map_span, span, Submodule.map_top]

theorem span_map_pi [Fintype α] :
    Submodule.span S (Set.range (fun x : α → R ↦ φ ∘ x)) = ⊤ := by
  classical
  apply top_unique
  rw [← (Pi.basisFun S α).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨j, rfl⟩
  refine ⟨Pi.single j 1, ?_⟩
  funext i
  simp [Pi.basisFun_apply, Pi.single_apply]

/-- A graph extends to the graph of the matrix obtained entrywise. -/
theorem extends_H [Fintype α] [Fintype β] (X : Matrix β α R) :
    Extends φ (H X).toSubmodule (H (X.map φ)).toSubmodule := by
  rw [H, H, point_toSubmodule, point_toSubmodule]
  apply extends_range φ _ _ (fun x : α → R ↦ φ ∘ x) (span_map_pi φ)
  intro x
  rw [incl_apply, incl_apply, LinearEquiv.refl_symm, LinearEquiv.refl_symm,
    LinearEquiv.refl_apply, LinearEquiv.refl_apply, mulVecLin_apply, mulVecLin_apply]
  exact Prod.ext rfl (funext (φ.map_mulVec X x))

theorem span_mapCoeffs (n : ℕ) :
    Submodule.span S (Set.range (mapCoeffs φ (n := n))) = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  rintro ⟨c, t⟩
  have expand : (c, t) = c • (1, (0 : Fin n → S)) +
      ∑ j, t j • ((0 : S), Pi.single j (1 : S)) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · funext j
      simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [expand]
  apply Submodule.add_mem
  · apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨(1, 0), Prod.ext (map_one φ) (funext fun _ ↦ map_zero φ)⟩
  · apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨(0, Pi.single j 1), Prod.ext (map_zero φ) ?_⟩
    funext i
    simp [mapCoeffs, Pi.single_apply]

/-- The range of a frame extends to the range of its mapped columns. -/
theorem extends_frameLin (F : Target R α β d) (i : ι) :
    Extends φ (LinearMap.range (frameLin F i))
      (LinearMap.range (frameLin (targetMap φ F) i)) :=
  extends_range φ _ _ (mapCoeffs φ) (span_mapCoeffs φ (d i))
    (fun c ↦ (frameLin_mapCoeffs φ F i c).symm)

end Schubert.Descent
