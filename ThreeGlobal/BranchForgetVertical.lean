module

public import ThreeGlobal.BranchForgetConstants

/-!
# Divisorial inertia on a coordinate fiber

Hold some coordinates constant and take affine divisorial inertia on
the others. Its center remains height one over the ground field. In a
common overfield all the designated coordinates are unchanged.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

namespace Branch

open ThreePlane.Cover Cardinal

variable {K L C I : Type} [Field K] [Field L] [Field C] [Algebra K L]
   [Algebra K C] [Algebra C L] [IsScalarTower K C L] [CharZero K] [Fintype I]

theorem inertia_constants_of_trdeg {x : I → L} (hi : AlgebraicIndependent K x)
    (S : Set I) (hC : Algebra.trdeg K C ≤ #S)
    (d : S → C) (ed : ∀ i : S, algebraMap C L (d i) = x i.val)
    {σ : L ≃ₐ[coordField C (x ∘ (Subtype.val : ↥(Sᶜ) → I))] L}
    (hs : σ ∈ inertia C (x ∘ (Subtype.val : ↥(Sᶜ) → I))) :
    ∃ (T : Type) (_ : Field T) (_ : Algebra K T) (i : L →ₐ[K] T) (t : I → T),
      (∀ k : S, t k.val = i (x k.val)) ∧ ∃ τ ∈ inertiaAt K x t, ∀ z, τ z = σ z := by
  classical
  have : CharZero C := Algebra.charZero_of_charZero K C
  let e := x ∘ (Subtype.val : ↥(Sᶜ) → I)
  obtain ⟨R, _, _, _, _, E, _, _, j, ρ, u, hj, _, hc, hu, ht, lift⟩ := model hs
  obtain ⟨T, _, _, _, i, h, _⟩ := common_overfield C L E
  let : Algebra K T := Algebra.compHom T (algebraMap K C)
  have : IsScalarTower K C T := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra K R := Algebra.compHom R (algebraMap K C)
  have : IsScalarTower K C R := IsScalarTower.of_algebraMap_eq' rfl
  let j' := j.restrictScalars K
  let ρ' := (h.comp ρ).restrictScalars K
  have : IsLocalHom ρ' := by
    constructor
    intro z hz
    apply (isUnit_map_iff ρ z).mp
    exact isUnit_iff_ne_zero.mpr (fun eq => hz.ne_zero ((congrArg h eq).trans (map_zero h)))
  let v : I → R := fun k => if hk : k ∈ S then algebraMap C R (d ⟨k,hk⟩) else u ⟨k,hk⟩
  have ev (k : S) : v k.val = algebraMap C R (d k) := dite_eq_left k.property
  have ev' (k : ↥(Sᶜ)) : v k.val = u k := dite_eq_right k.property
  have jv : j' ∘ v = x := by
    funext k
    by_cases hk : k ∈ S
    · exact (congrArg j (ev ⟨k,hk⟩)).trans ((j.commutes _).trans (ed ⟨k,hk⟩))
    exact (congrArg j (ev' ⟨k,hk⟩)).trans (congrFun hu ⟨k,hk⟩)
  let t := ρ' ∘ v
  have et (k : S) : t k.val = algebraMap C T (d k) :=
    (congrArg (h.comp ρ) (ev k)).trans ((h.comp ρ).commutes _)
  have eti (k : S) : t k.val = i (x k.val) :=
    (et k).trans ((i.commutes _).symm.trans (congrArg i (ed k)))
  have et' : t ∘ (Subtype.val : ↥(Sᶜ) → I) = h ∘ (ρ ∘ u) :=
    funext fun k => congrArg ρ' (ev' k)
  have ht' : (entryIdeal K t).height = 1 := by
    apply height_rest t S hC _ (fun k => ⟨d k, (et k).symm⟩)
    · rw [et', entryIdeal_map]
      exact ht
    rw [show t ∘ (Subtype.val : S → I) = i.restrictScalars K ∘ (x ∘ Subtype.val) from
      funext eti]
    exact (hi.comp _ Subtype.val_injective).map (f := i.restrictScalars K) i.injective.injOn
  let B := (coordField C e).restrictScalars K
  have le : coordField K x ≤ B := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨k,rfl⟩
    by_cases hk : k ∈ S
    · exact ed ⟨k,hk⟩ ▸ (coordField C e).algebraMap_mem (d ⟨k,hk⟩)
    exact IntermediateField.subset_adjoin C _ ⟨⟨k,hk⟩,rfl⟩
  let τ : L ≃ₐ[coordField K x] L := AlgEquiv.ofCommutes σ.toRingEquiv
    (fun z => σ.commutes (IntermediateField.inclusion le z))
  refine ⟨T, inferInstance, inferInstance, i.restrictScalars K, t, eti, τ, ?_, fun _ => rfl⟩
  apply inertiaAt_of_model hi j' hj (Compares.mono (B := B) hc le) ρ' v jv ht'
  intro z
  obtain ⟨y, eq, e'⟩ := lift 1 z
  rw [pow_one] at eq
  exact ⟨y,eq,congrArg h e'⟩

theorem inertia_constants {x : I → L} (hi : AlgebraicIndependent K x) (S : Set I)
    {σ : L ≃ₐ[coordField (constants K x S) (x ∘ (Subtype.val : ↥(Sᶜ) → I))] L}
    (hs : σ ∈ inertia (constants K x S) (x ∘ (Subtype.val : ↥(Sᶜ) → I))) :
    ∃ (T : Type) (_ : Field T) (_ : Algebra K T) (i : L →ₐ[K] T) (t : I → T),
      (∀ k : S, t k.val = i (x k.val)) ∧ ∃ τ ∈ inertiaAt K x t, ∀ z, τ z = σ z := by
  have : IsScalarTower K (constants K x S) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact inertia_constants_of_trdeg hi S (constants_trdeg_le K x S)
    (constantEntries K x S) (fun _ => rfl) hs

end Branch

end ThreePlane.Exchange
