module

public import Schubert.FiniteEtaleOpen

@[expose] public section

/-! # Comparing the source and target definitions of branch points -/

noncomputable section
namespace Schubert.ProperOpen
open CategoryTheory AlgebraicGeometry

universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y)

def etalePart : X.Opens :=
  ⟨{x | ∃ U : X.Opens, x ∈ U ∧ Etale (U.ι ≫ f)}, by
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨U,hx,he⟩
    exact ⟨U,fun y hy => ⟨U,hy,he⟩,U.isOpen,hx⟩⟩

theorem etale_part : Etale ((etalePart f).ι ≫ f) := by
  let U := etalePart f
  have h (x : U) : ∃ V : U.toScheme.Opens, x ∈ V ∧ Etale (V.ι ≫ U.ι ≫ f) := by
    obtain ⟨W,hx,he⟩ := x.property
    let V := U.ι ⁻¹ᵁ W
    refine ⟨V,hx,?_⟩
    have eq := U.ι.resLE_comp_ι (U := W) (V := V) le_rfl
    rw [← Category.assoc,← eq,Category.assoc]
    infer_instance
  choose V hv et using h
  let : IsZariskiLocalAtSource @Etale.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
  apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @Etale) V _ et
  exact top_le_iff.mp fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x,hv x⟩

theorem preimage_etale (V : Y.Opens) (h : Etale (f ∣_ V)) : f ⁻¹ᵁ V ≤ etalePart f := by
  intro x hx
  refine ⟨f ⁻¹ᵁ V,hx,?_⟩
  rw [← morphismRestrict_ι]
  infer_instance

variable [IsProper f]

def ramification : Set X := {x | f x ∈ finiteOpen f ∧ x ∉ etalePart f}

def branch : Set Y := {y | y ∈ finiteOpen f ∧
  ¬ ∃ V : Y.Opens, y ∈ V ∧ Etale (f ∣_ V)}

theorem branch_eq : branch f = f '' ramification f := by
  ext y
  constructor
  · rintro ⟨hy,h⟩
    by_contra hn
    have incl : ∀ x : X, f x = y → x ∈ etalePart f := by
      intro x hx
      by_contra he
      exact hn ⟨x,⟨hx.symm ▸ hy,he⟩,hx⟩
    obtain ⟨V,hv,-,le⟩ := shrink f hy _ incl
    exact h ⟨V,hv,etale_over f _ _ (etale_part f) le⟩
  · rintro ⟨x,⟨hx,he⟩,rfl⟩
    refine ⟨hx,?_⟩
    rintro ⟨V,hv,h⟩
    exact he (preimage_etale f V h hv)

end Schubert.ProperOpen
