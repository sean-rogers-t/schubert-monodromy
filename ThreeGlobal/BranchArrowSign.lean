module

public import ThreeGlobal.BranchArrowSignFlat

/-!
# Existence of a branch preserving the entire special rank vector
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover ThreePlane.Affine

namespace Branch

open scoped IntermediateField.algebraAdjoinAdjoin

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R]
    [Algebra K L] [Algebra K E] [Algebra K R] {n : ℕ} {r : VectorZ ι n}
    {ar : ι → Arrows n L} {f : fixing K ar}
    {j : R →ₐ[K] L} {ρ : R →ₐ[K] E} {X Y : Fiber ar r}

namespace Duo

/-- For two moved packets, one relative orientation realizes the
special sum dimensions at every vertex. No distinctness hypothesis on
the two swaps is needed. -/
theorem flat_or_rev [CharZero K] [Fintype ι] [IsAlgClosed L] [IsAlgClosed E]
    [IsDomain R] [IsLocalHom ρ]
    (d : Duo f j ρ X) (e : Duo f j ρ Y) (q : Problem K ar r)
    (hj : Function.Injective j) (hc : Compares (coordField K (entries ar)) j.toRingHom)
    (i : L →ₐ[K] E) (x : Entry ι n → R)
    (ex : j ∘ x = entries ar) {a : ι → Arrows n E} (ey : ρ ∘ x = entries a)
    (ht : (entryIdeal K (entries a)).height = 1)
    (iv : Function.Involutive (action K ar r f))
    (mx : action K ar r f X ≠ X) (my : action K ar r f Y ≠ Y) :
    Flat d e ∨ Flat (d.rev iv) e := by
  obtain ⟨g,U,V,W,hU,hV,hW,sU,sW,red,pivot⟩ := d.common_chart e
  obtain ⟨t,nt,rt,scaleT,sharp⟩ := scale q X (action K ar r f X) g U V mx hj hc hU hV red
  obtain ⟨bU,cU,oU⟩ := d.fold q mx hj i x ex ey ht
  obtain ⟨bW,cW,oW⟩ := e.fold q my hj i x ex ey ht
  have h := g.flat_lifts ht j hj ρ x ex ey U V W
    (hU.symm ▸ X.property.1) (hV.symm ▸ (action K ar r f X).property.1)
    (hW.symm ▸ Y.property.1) pivot t nt rt scaleT sharp
    (sU.symm ▸ bU) (sW.symm ▸ bW) (sU.symm ▸ cU) (sW.symm ▸ cW)
    (sU.symm ▸ oU) (sW.symm ▸ oW)
  rw [hU,hV,hW,sU,sW] at h
  rw [Flat,Flat,rev_special]
  exact h

end Duo

end Branch

end ThreePlane.Exchange
