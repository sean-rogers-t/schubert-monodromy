module

public import ThreeGlobal.BranchArrowNormal
public import ThreeGlobal.ExchangeExtremes

import Schubert.PenSimpleGeneric

/-!
# Differentiating the critical hyperplane

Prescribing derivatives of all independent arrow entries gives every
attainable velocity. Commutators give symmetry of second derivatives
modulo the common tangent hyperplane.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open ThreePlane.Cover

namespace Branch

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}

variable {I S : Packet ι n L} {W : Submodule L (Motions ι n L)}


def rate (D : Derivation K L L) (M : Motions ι n L) : Motions ι n L :=
  fun b => (M b).map D

def speed (D : Derivation K L L) (ar : ι → Arrows n L) : Motions ι n L :=
  fun b => (matrixOf ar b).map D

private def bracketD (D E : Derivation K L L) : Derivation K L L :=
  Derivation.mk' (D.toLinearMap.comp E.toLinearMap - E.toLinearMap.comp D.toLinearMap)
    fun x y => by
      simp only [LinearMap.sub_apply,LinearMap.comp_apply,Derivation.coeFn_coe,
        Derivation.leibniz,smul_eq_mul,map_add]
      ring

theorem speed_bracket (D E : Derivation K L L) (ar : ι → Arrows n L) :
    ∃ Z : Derivation K L L, speed Z ar = rate D (speed E ar) - rate E (speed D ar) :=
  ⟨bracketD D E,rfl⟩

variable [CharZero K] [Fintype ι]

theorem speed_of_mem (ht : (entryIdeal K (entries ar)).height = 1)
    (ha : preserved ar H) (crit : attained ar H ≠ ⊤)
    {M : Motions ι n L} (hM : M ∈ attained ar H) :
    ∃ D : Derivation K L L, M = speed D ar := by
  classical
  let := Fintype.ofFinite (Entry ι n)
  obtain ⟨p, hp⟩ := entryIdeal_principal_of_height_le_one ht.le
  obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp (show p.vars ≠ ∅ from by
    intro h
    have eq := generator_eq_zero_of_vars_empty hp h
    exact Ideal.ne_bot_of_height_eq_one ht (hp.trans (Ideal.span_singleton_eq_bot.mpr eq)))
  let e := fun b : ArmArrow ι n => Matrix.of fun s t =>
    if (⟨b,s,t⟩ : Entry ι n) = i then (1 : L) else 0
  have aux (N : Motions ι n L) :
      ∃ c : L, ∃ D : Derivation K L L, N - c • e = speed D ar := by
    have : CharZero L := Algebra.charZero_of_charZero K L
    obtain ⟨D, hD⟩ := Schubert.PenSimple.prescribe (independent_except_of_principal hp hi)
      (fun t => N t.val.1 t.val.2.1 t.val.2.2)
    let c := N i.1 i.2.1 i.2.2 - D (entries ar i)
    have eq : N - c • e = fun b => (matrixOf ar b).map D := by
      funext b
      ext s t
      have he (j : Entry ι n) :
          N j.1 j.2.1 j.2.2 - c * (if j = i then 1 else 0) = D (entries ar j) := by
        by_cases h : j = i
        · subst j
          rw [ite_eq_left rfl, mul_one, show c = _ from rfl, sub_sub_cancel]
        rw [ite_eq_right h, mul_zero, sub_zero]
        exact (hD ⟨j,h⟩).symm
      exact he ⟨b,s,t⟩
    exact ⟨c,D,eq⟩
  have miss : e ∉ attained ar H := by
    intro he
    apply crit
    apply eq_top_iff.mpr
    intro N _
    obtain ⟨c,D,h⟩ := aux N
    have hm : N - c • e ∈ attained ar H := h.symm ▸ derived_attained D ha
    simpa only [sub_add_cancel] using (attained ar H).add_mem hm ((attained ar H).smul_mem c he)
  obtain ⟨c,D,h⟩ := aux M
  have hm : M - c • e ∈ attained ar H := h.symm ▸ derived_attained D ha
  have hz : c = 0 := by
    by_contra v
    apply miss
    simpa only [sub_sub_cancel,inv_smul_smul₀ v] using
      (attained ar H).smul_mem c⁻¹ ((attained ar H).sub_mem hM hm)
  exact ⟨D,by simpa only [hz,zero_smul,sub_zero] using h⟩

end Branch

end ThreePlane.Exchange
