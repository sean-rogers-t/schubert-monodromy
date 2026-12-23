module

public import ThreePlane.Ramification
public import ThreeCover.GenericAction

/-!
# Galois action on Schubert solution planes

An automorphism of the coefficient field conjugates a plane by acting on every
ambient coordinate. This preserves all intersection dimensions with flags
represented by fixed frames. The action and its transfer lemmas use no
finiteness, normality, or branch assumptions.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Cover

open Equiv

variable {G X Y : Type*} [Group G] {ρ : G →* Perm X} {τ : G →* Perm Y}
    (e : X ≃ Y) (he : ∀ σ x, e (ρ σ x) = τ σ (e x))

include he

theorem equivariant_symm (σ : G) (y : Y) :
    e.symm (τ σ y) = ρ σ (e.symm y) := by
  apply e.injective
  rw [he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem HasSwap.transfer (s : HasSwap ρ) : HasSwap τ := by
  obtain ⟨σ, u, v, huv, hu, hv, hf⟩ := s
  refine ⟨σ, e u, e v, e.injective.ne huv, ?_, ?_, ?_⟩
  · rw [← he, hu]
  · rw [← he, hv]
  · intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    intro hxu hxv
    rw [← he, hf x (fun h => hxu (congrArg e h)) (fun h => hxv (congrArg e h))]

theorem Twice.transfer (d : Twice ρ) : Twice τ := by
  intro a b c d'
  obtain ⟨x, rfl⟩ := e.surjective a
  obtain ⟨y, rfl⟩ := e.surjective b
  obtain ⟨u, rfl⟩ := e.surjective c
  obtain ⟨v, rfl⟩ := e.surjective d'
  intro hxy huv
  obtain ⟨σ, hx, hy⟩ := d x y u v (fun h => hxy (congrArg e h)) (fun h => huv (congrArg e h))
  exact ⟨σ, by rw [← he, hx], by rw [← he, hy]⟩

theorem surjective_of_equivariant (s : Function.Surjective ρ) : Function.Surjective τ := by
  intro t
  obtain ⟨σ, hσ⟩ := s (e.symm.permCongr t)
  refine ⟨σ, Perm.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [← he, hσ, Equiv.permCongr_apply, Equiv.apply_symm_apply]
  rfl

end ThreePlane.Cover

namespace ThreePlane.Frame

open Module Equiv Cover

variable {F E ι : Type*} [Field F] [Field E] [Algebra F E]
variable {n k m : ℕ} {g : ι → Frame E (Fin n)} {a : ι → Fin k → ℕ}

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- Ambient semilinear map, acting by the same field automorphism in each coordinate. -/
def conjugateVec (σ : E ≃ₐ[F] E) :
    (Fin n → E) ≃ₛₗ[RingHomClass.toRingHom σ.toRingEquiv] (Fin n → E) where
  toFun x i := σ (x i)
  invFun x i := σ.symm (x i)
  left_inv _ := funext fun _ => σ.symm_apply_apply _
  right_inv _ := funext fun _ => σ.apply_symm_apply _
  map_add' _ _ := funext fun _ => map_add σ _ _
  map_smul' _ _ := funext fun _ => map_mul σ _ _

def conjugatePlane (σ : E ≃ₐ[F] E) (P : Submodule E (Fin n → E)) :
    Submodule E (Fin n → E) := P.map (conjugateVec σ).toLinearMap

theorem mem_conjugatePlane (σ : E ≃ₐ[F] E) (P : Submodule E (Fin n → E)) (x : Fin n → E) :
    x ∈ conjugatePlane σ P ↔ (fun i => σ.symm (x i)) ∈ P := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    change (conjugateVec σ).symm (conjugateVec σ y) ∈ P
    rwa [LinearEquiv.symm_apply_apply]
  · intro h
    exact ⟨_, h, (conjugateVec σ).apply_symm_apply x⟩

theorem conjugatePlane_one (F : Type*) [Field F] [Algebra F E] (P : Submodule E (Fin n → E)) :
    conjugatePlane (1 : E ≃ₐ[F] E) P = P := by
  ext x
  rw [mem_conjugatePlane]
  rfl

theorem conjugatePlane_mul (σ τ : E ≃ₐ[F] E) (P : Submodule E (Fin n → E)) :
    conjugatePlane (σ * τ) P = conjugatePlane σ (conjugatePlane τ P) := by
  ext x
  rw [mem_conjugatePlane, mem_conjugatePlane, mem_conjugatePlane]
  rfl

theorem conjugatePlane_finrank (σ : E ≃ₐ[F] E) (P : Submodule E (Fin n → E)) :
    finrank E (conjugatePlane σ P) = finrank E P := by
  let e := (conjugateVec σ).submoduleMap P
  exact congrArg Cardinal.toNat
    (rank_eq_of_equiv_equiv σ e.toAddEquiv σ.bijective (fun s x => e.map_smulₛₗ s x)).symm

theorem conjugatePlane_inf (σ : E ≃ₐ[F] E) (P Q : Submodule E (Fin n → E)) :
    conjugatePlane σ (P ⊓ Q) = conjugatePlane σ P ⊓ conjugatePlane σ Q :=
  Submodule.map_inf _ (conjugateVec σ).injective

/-- A flag representative with entries fixed by the base-field automorphisms. -/
def FixedEntries (F : Type*) [Field F] [Algebra F E] (g : ι → Frame E (Fin n)) : Prop :=
  ∀ (σ : E ≃ₐ[F] E) i j r, σ (g i j r) = g i j r

theorem fixedEntries_of_range (F : Type*) [Field F] [Algebra F E]
    (h : ∀ i j r, g i j r ∈ Set.range (algebraMap F E)) :
    FixedEntries F g := by
  intro σ i j r
  obtain ⟨x, hx⟩ := h i j r
  rw [← hx, σ.commutes]

theorem FixedEntries.fix_flag (hg : FixedEntries F g) (σ : E ≃ₐ[F] E) (i : ι) (t : ℕ) :
    conjugatePlane σ (flag (g i) t) = flag (g i) t := by
  have he : (fun j => (conjugateVec σ).toLinearMap (g i j)) = g i :=
    funext fun j => funext fun r => hg σ i j r
  unfold conjugatePlane flag step
  rw [Submodule.map_span, Set.image_image, he]

theorem FixedEntries.intersection (hg : FixedEntries F g) (σ : E ≃ₐ[F] E)
    (P : Submodule E (Fin n → E)) (i : ι) (t : ℕ) :
    finrank E ↥(conjugatePlane σ P ⊓ flag (g i) t) = finrank E ↥(P ⊓ flag (g i) t) := by
  rw [← conjugatePlane_finrank σ (P ⊓ flag (g i) t), conjugatePlane_inf, hg.fix_flag]

theorem Solution.conjugate {P : Submodule E (Fin n → E)} (h : Solution g a m P)
    (hg : FixedEntries F g) (σ : E ≃ₐ[F] E) : Solution g a m (conjugatePlane σ P) := by
  refine ⟨(conjugatePlane_finrank σ P).trans h.1, fun i j => ?_⟩
  unfold steps
  rw [hg.intersection]
  exact h.2 i j

/-- The intrinsic action on actual Schubert planes, without a choice of affine coordinates. -/
def solutionAction (a : ι → Fin k → ℕ) (m : ℕ) (hg : FixedEntries F g) :
    (E ≃ₐ[F] E) →* Perm ↥(solutions g a m) where
  toFun σ := {
    toFun P := ⟨conjugatePlane σ P.val, Solution.conjugate P.property hg σ⟩
    invFun P := ⟨conjugatePlane σ⁻¹ P.val, Solution.conjugate P.property hg σ⁻¹⟩
    left_inv P := Subtype.ext ((conjugatePlane_mul σ⁻¹ σ P.val).symm.trans (by
      rw [inv_mul_cancel, conjugatePlane_one]))
    right_inv P := Subtype.ext ((conjugatePlane_mul σ σ⁻¹ P.val).symm.trans (by
      rw [mul_inv_cancel, conjugatePlane_one]))
  }
  map_one' := Perm.ext fun P => Subtype.ext (conjugatePlane_one F P.val)
  map_mul' σ τ := Perm.ext fun P => Subtype.ext (conjugatePlane_mul σ τ P.val)

theorem solutionAction_apply (hg : FixedEntries F g) (σ : E ≃ₐ[F] E)
    (P : ↥(solutions g a m)) :
    (solutionAction a m hg σ P).val = conjugatePlane σ P.val := rfl

/-- Base extension of a plane's underlying set of vectors along a field map. -/
def fieldImage {L : Type*} [Field L] [Algebra F L] (φ : E →ₐ[F] L)
    (P : Submodule E (Fin n → E)) : Submodule L (Fin n → L) :=
  Submodule.span L ((fun (x : Fin n → E) i => φ (x i)) '' (P : Set (Fin n → E)))

theorem conjugatePlane_eq_fieldImage (σ : E ≃ₐ[F] E) (P : Submodule E (Fin n → E)) :
    conjugatePlane σ P = fieldImage σ.toAlgHom P := by
  have h := Submodule.map_span (conjugateVec σ).toLinearMap (P : Set (Fin n → E))
  rw [Submodule.span_eq] at h
  exact h

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra R F]
    [Algebra R E] [IsScalarTower R F E]
    (hg : FixedEntries F g) (e : (S →ₐ[R] E) ≃ ↥(solutions g a m))

/-- Equivariant identification preserves both group-theoretic tests, in both directions. -/
theorem transfer_action
    (he : ∀ σ f, e (genericAction R S F E σ f) = solutionAction a m hg σ (e f)) :
    (HasSwap (genericAction R S F E) ↔ HasSwap (solutionAction a m hg)) ∧
      (Twice (genericAction R S F E) ↔ Twice (solutionAction a m hg)) :=
  ⟨⟨HasSwap.transfer e he, HasSwap.transfer e.symm (equivariant_symm e he)⟩,
    ⟨Twice.transfer e he, Twice.transfer e.symm (equivariant_symm e he)⟩⟩

/-- Functoriality requires only that vectors map into the plane at the new point. -/
def NaturalPlanes (F : Type*) [Field F] [Algebra R F] [Algebra F E] [IsScalarTower R F E]
    (e : (S →ₐ[R] E) ≃ ↥(solutions g a m)) : Prop :=
  ∀ (φ : E →ₐ[F] E) f (x : Fin n → E), x ∈ (e f).val →
    (fun r => φ (x r)) ∈ (e ((φ.restrictScalars R).comp f)).val

theorem equivariant_of_natural (hn : NaturalPlanes F e) (σ : E ≃ₐ[F] E) (f : S →ₐ[R] E) :
    e (genericAction R S F E σ f) = solutionAction a m hg σ (e f) := by
  apply Subtype.ext
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x, hx, rfl⟩
    exact hn σ.toAlgHom f x hx
  · exact (solutionAction a m hg σ (e f)).property.1.trans
      (e (genericAction R S F E σ f)).property.1.symm

theorem transfer_natural (hn : NaturalPlanes F e) :
    (HasSwap (genericAction R S F E) ↔ HasSwap (solutionAction a m hg)) ∧
      (Twice (genericAction R S F E) ↔ Twice (solutionAction a m hg)) :=
  transfer_action hg e (equivariant_of_natural hg e hn)

/-- A natural identification for the usual span-of-images definition of base change
suffices. Only its endomorphism instances are needed here. -/
theorem naturalPlanes_of_fieldImage
    (h : ∀ (φ : E →ₐ[F] E) f, (e ((φ.restrictScalars R).comp f)).val =
      fieldImage φ (e f).val) : NaturalPlanes F e := by
  intro φ f x hx
  rw [h]
  exact Submodule.subset_span ⟨x, hx, rfl⟩

/-- Transport a swap and the implication from double transitivity to full symmetry. -/
theorem solution_action_of_natural (hn : NaturalPlanes F e)
    (s : HasSwap (genericAction R S F E))
    (d : Twice (genericAction R S F E) → Function.Surjective (genericAction R S F E)) :
    HasSwap (solutionAction a m hg) ∧
      (Twice (solutionAction a m hg) → Function.Surjective (solutionAction a m hg)) := by
  obtain ⟨hs, hd⟩ := transfer_natural hg e hn
  exact ⟨hs.mp s, fun h => surjective_of_equivariant e
    (equivariant_of_natural hg e hn) (d (hd.mpr h))⟩

end ThreePlane.Frame

