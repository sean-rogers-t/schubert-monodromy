module

public import Schubert.OrderLocal

@[expose] public section

/-!
# Pullback on local rings of slices

A ring map taking the equations into the new equation ideal descends to
the quotients. Compatibility with evaluation identifies the first point
ideal with the inverse image of the second, giving a local homomorphism.
-/

noncomputable section
namespace Schubert.Jet

variable {A B K : Type*} [CommRing A] [CommRing B] [Field K]
  (E : A →+* K) (I : Ideal A) (hI : I ≤ RingHom.ker E)
  (F : B →+* K) (J : Ideal B) (hJ : J ≤ RingHom.ker F)
  (φ : A →+* B) (eq : ∀ p, F (φ p) = E p) (hi : Ideal.map φ I ≤ J)

/-- Pull back functions represented in the two local rings. -/
def localPull : LocalRingAt E I hI →+* LocalRingAt F J hJ :=
  Localization.localRingHom (pointIdeal E I hI) (pointIdeal F J hJ)
    (Ideal.quotientMap J φ (Ideal.map_le_iff_le_comap.mp hi)) (by
      apply Ideal.ext
      intro x
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [Ideal.mem_comap, Ideal.quotientMap_mk]
      change E p = 0 ↔ F (φ p) = 0
      rw [eq])

@[simp] theorem localPull_apply (p : A) :
    localPull E I hI F J hJ φ eq hi (localMap E I hI p) = localMap F J hJ (φ p) := by
  rw [localPull, localMap, RingHom.comp_apply, Localization.localRingHom_to_map,
    Ideal.quotientMap_mk]
  rfl

instance localPull_isLocalHom : IsLocalHom (localPull E I hI F J hJ φ eq hi) := by
  unfold localPull
  infer_instance

end Schubert.Jet
