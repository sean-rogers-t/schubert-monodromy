module

public import Schubert.IrreducibleMarked
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

@[expose] public section

/-!
# Shrinking a generically finite proper map over the base

If the source is irreducible then its generic point has no distinct
specialization in the same finite fiber. The complement of any nonempty
open upstairs therefore misses a nonempty open downstairs. In particular
one nonempty étale open upstairs suffices to obtain a finite étale
cover over a dense open of the base.
-/

noncomputable section
namespace Schubert.ProperOpen
open CategoryTheory AlgebraicGeometry

universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y)

theorem etale_over (U : X.Opens) (V : Y.Opens) (e : Etale (U.ι ≫ f))
    (h : f ⁻¹ᵁ V ≤ U) : Etale (f ∣_ V) := by
  have : Etale (f ∣_ V ≫ V.ι) := by
    rw [morphismRestrict_ι,← X.homOfLE_ι h,Category.assoc]
    exact inferInstanceAs (Etale (X.homOfLE h ≫ (U.ι ≫ f)))
  exact Etale.of_comp _ V.ι

variable [IsProper f]

theorem discrete_at {y : Y} (hy : y ∈ finiteOpen f) :
    _root_.IsDiscrete (f ⁻¹' {y}) := by
  have := (mem_iff_isFinite_fiber f y).mp hy
  have : IsLocallyArtinian (f.fiber y) :=
    .of_locallyQuasiFinite (f.fiberToSpecResidueField y)
  exact ⟨(f.fiberHomeo y).discreteTopology⟩

/-- Remove the proper image of a closed complement. -/
theorem shrink {y : Y} (hy : y ∈ finiteOpen f) (U : X.Opens)
    (incl : ∀ x : X, f x = y → x ∈ U) :
    ∃ V : Y.Opens, y ∈ V ∧ V ≤ finiteOpen f ∧ f ⁻¹ᵁ V ≤ U := by
  let W : Y.Opens := ⟨(f '' (U : Set X)ᶜ)ᶜ,
    (f.isClosedMap _ U.isOpen.isClosed_compl).isOpen_compl⟩
  refine ⟨finiteOpen f ⊓ W,⟨hy,?_⟩,inf_le_left,?_⟩
  · rintro ⟨x,hx,e⟩
    exact hx (incl x e)
  · intro x hx
    by_contra hn
    exact hx.2 ⟨x,hn,rfl⟩

theorem generic_shrink [IrreducibleSpace X]
    (hf : f (genericPoint X) ∈ finiteOpen f)
    (U : X.Opens) (ne : (U : Set X).Nonempty) :
    ∃ V : Y.Opens, f (genericPoint X) ∈ V ∧ V ≤ finiteOpen f ∧ f ⁻¹ᵁ V ≤ U := by
  obtain ⟨x,hx⟩ := ne
  apply shrink f hf U
  intro z hz
  have eq : genericPoint X = z := (discrete_at f hf).eq_of_specializes
    (genericPoint_specializes z) rfl hz
  rw [← eq]
  exact (genericPoint_specializes x).mem_open U.isOpen hx

theorem generic_etale [IrreducibleSpace X] [IrreducibleSpace Y]
    (hf : f (genericPoint X) ∈ finiteOpen f) (U : X.Opens)
    (ne : (U : Set X).Nonempty) (e : Etale (U.ι ≫ f)) :
    ∃ V : Y.Opens, (V : Set Y).Nonempty ∧ Dense (X := Y) V ∧
      V ≤ finiteOpen f ∧ IsFinite (f ∣_ V) ∧ Etale (f ∣_ V) := by
  obtain ⟨V,hV,hle,hsub⟩ := generic_shrink f hf U ne
  exact ⟨V,⟨_,hV⟩,V.isOpen.dense ⟨_,hV⟩,hle,(restrict_isFinite_iff _ _).mpr hle,
    etale_over f U V e hsub⟩

end Schubert.ProperOpen

namespace Schubert.Relative
open CategoryTheory AlgebraicGeometry
universe u
variable (k : Type u) [Field k] [CharZero k] {α β ι : Type u}
    [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

theorem generic_etale_of_open
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β) (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (U : (Marked k α β a).Opens) (ne : (U : Set (Marked k α β a)).Nonempty)
    (e : Etale (U.ι ≫ projection k α β a)) :
    ∃ V : (Base k α β a).Opens, (V : Set (Base k α β a)).Nonempty ∧
      Dense (X := Base k α β a) V ∧ V ≤ finiteOpen k α β a ∧
      IsFinite (projection k α β a ∣_ V) ∧ Etale (projection k α β a ∣_ V) := by
  let := projection_proper k α β a
  let := irreducible_source k hk hm cap total
  let := irreducible_base (β := β) (a := a) k hk
  rw [← finite_open_eq]
  apply ProperOpen.generic_etale (projection k α β a) _ U ne e
  obtain ⟨x,hx⟩ := generic_hit k hk hm cap total
  rw [finite_open_eq]
  exact ((genericPoint_specializes x).map (projection k α β a).continuous).mem_open
    (finiteOpen k α β a).isOpen (hx.symm ▸ generic_finite k hk hm cap total)

end Schubert.Relative
