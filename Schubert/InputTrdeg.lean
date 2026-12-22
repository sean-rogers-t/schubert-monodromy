module

public import Schubert.GenericTrdeg
public import Schubert.BaseCharts
public import Schubert.ReducedIncidence

@[expose] public section

/-!
# Transcendence degree of the actual input and marked schemes

Read the input value on a polynomial chart and the marked value on
the nonempty finite open. No fiber count or intersection formula is
used.
-/

noncomputable section
namespace Schubert.Relative
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry RedClosure

universe u

theorem quasiFiniteAt_restrict {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opens) [IsFinite (f ∣_ U)] (x : X) (h : f x ∈ U) :
    f.QuasiFiniteAt x := by
  let z : f ⁻¹ᵁ U := ⟨x,h⟩
  have : ((f ⁻¹ᵁ U).ι ≫ f).QuasiFiniteAt z := by
    rw [← morphismRestrict_ι]
    exact Scheme.Hom.quasiFiniteAt (f ∣_ U ≫ U.ι) z
  have h' := (Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion
    (f:=(f ⁻¹ᵁ U).ι) (g:=f) (x:=z)).mp this
  exact h'

variable (k : Type u) [Field k] {α β ι : Type u}
    [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)

include hk in
theorem base_trdeg [IsIntegral (Base k α β a)] :
    letI := functionAlgebra (prod.fst : Base k α β a ⟶ Spec ↧k)
    Algebra.trdeg k (Base k α β a).functionField =
      (BranchChart.inputDimension α β a : Cardinal.{u}) := by
  let b := genericPoint (Base k α β a)
  obtain ⟨I,_,n,g,_,hb,hf⟩ := base_chart k α β a hk b
  let : IsDominant g := (isDominant_iff g).mpr (g.isOpenEmbedding.isOpen_range.dense ⟨b,hb⟩)
  have eq : g ≫ prod.fst = affineStructure k I := hf
  have h := trdeg_of_quasiFinite prod.fst g (g.quasiFiniteAt _)
  rw [eq] at h
  let := functionAlgebra (affineStructure k I)
  exact h.symm.trans ((trdeg_of_equiv (affineFunction k I)).trans (congrArg Nat.cast n))

variable [CharZero k]

include hk hm cap total in
theorem generic_quasi_finite [IsIntegral (Base k α β a)] [IsIntegral (Marked k α β a)] :
    (projection k α β a).QuasiFiniteAt (genericPoint (Marked k α β a)) := by
  let := dominant k hk hm cap total
  let := finite_over_open k α β a
  apply quasiFiniteAt_restrict _ (finiteOpen k α β a)
  rw [generic_image,← (genericInput_generic k hk).eq (genericPoint_spec (Base k α β a))]
  exact generic_finite k hk hm cap total

include hk hm cap total in
theorem projection_trdeg [IsIntegral (Base k α β a)] [IsIntegral (Marked k α β a)] :
    letI := functionAlgebra (prod.fst : Base k α β a ⟶ Spec ↧k)
    letI := functionAlgebra (toField k α β a)
    Algebra.trdeg k (Marked k α β a).functionField =
      Algebra.trdeg k (Base k α β a).functionField := by
  let := dominant k hk hm cap total
  exact trdeg_of_quasiFinite prod.fst (projection k α β a)
    (generic_quasi_finite k hk hm cap total)

include hk hm cap total in
theorem marked_trdeg [IsIntegral (Marked k α β a)] :
    letI := functionAlgebra (toField k α β a)
    Algebra.trdeg k (Marked k α β a).functionField =
      (BranchChart.inputDimension α β a : Cardinal.{u}) := by
  let := irreducible_base (β:=β) (a:=a) k hk
  let := (base_domain_factors k α β a).reduced
  let := isIntegral_of_irreducibleSpace_of_isReduced (Base k α β a)
  exact (projection_trdeg k hk hm cap total).trans (base_trdeg k hk)

end Schubert.Relative
