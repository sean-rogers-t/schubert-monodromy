module

public import ThreePlane.Extract
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Dimension of a nested conormal span

Rows are indexed from zero, so the row of index `j` has first factor of
dimension `j.val + 1`. No basis or direct-sum assumption is needed.
-/

@[expose] public section

namespace ThreePlane

open Module

variable {F V W J : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

section Family

variable {k : ℕ} [FiniteDimensional F W] {K : Fin k → Submodule F W}

/-- Choose one independent vector per step so that each initial segment spans its
prescribed space. The ambient space may be larger than the last step. -/
theorem exists_adapted_family (hK : Monotone K)
    (hdim : ∀ j, finrank F (K j) = j.val + 1) :
    ∃ x : Fin k → W, LinearIndependent F x ∧
      ∀ j, K j = Submodule.span F (x '' Set.Iic j) := by
  let P : Fin k → Submodule F W := fun j ↦
    if h : 0 < j.val then K ⟨j.val - 1, by omega⟩ else ⊥
  have hrank (j : Fin k) : finrank F (P j) = j.val := by
    by_cases hj : 0 < j.val
    · unfold P
      rw [dite_eq_left hj, hdim]
      change j.val - 1 + 1 = j.val
      omega
    · unfold P
      rw [dite_eq_right hj, finrank_bot]
      omega
  have hprev {i j : Fin k} (hij : i < j) : K i ≤ P j := by
    unfold P
    split
    · exact hK (show i.val ≤ j.val - 1 by omega)
    · omega
  have hchoose (j : Fin k) : ∃ y ∈ K j, y ∉ P j := by
    apply Set.not_subset.mp
    intro hle
    have h := Submodule.finrank_mono (show K j ≤ P j from hle)
    rw [hdim, hrank] at h
    omega
  obtain ⟨x, hx⟩ := Classical.axiomOfChoice hchoose
  have hli : LinearIndependent F x := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro c hc i
    by_contra hi
    obtain ⟨j, hj⟩ := (Set.toFinite {j | c j ≠ 0}).exists_maximal ⟨i, hi⟩
    have hq : (P j).mkQ (∑ a, c a • x a) = 0 := by rw [hc, map_zero]
    rw [map_sum, Finset.sum_eq_single j] at hq
    · rw [map_smul] at hq
      have hz := (smul_eq_zero.mp hq).resolve_left hj.1
      exact (hx j).2 ((Submodule.Quotient.mk_eq_zero _).mp hz)
    · intro a _ haj
      by_cases ha : c a = 0
      · simp [ha]
      have hlt : a < j := lt_of_le_of_ne (hj.le ha) haj
      have hz : (P j).mkQ (x a) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (hprev hlt (hx a).1)
      rw [map_smul, hz, smul_zero]
    · simp
  refine ⟨x, hli, fun j ↦ ?_⟩
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hij, rfl⟩
    exact hK hij (hx i).1
  · have hrest : LinearIndependent F (fun i : Set.Iic j ↦ x i) :=
      hli.comp (Subtype.val : Set.Iic j → Fin k) Subtype.val_injective
    rw [Set.image_eq_range, finrank_span_eq_card hrest, Fintype.card_Iic, Fin.card_Iic, hdim]

/-- For a flag filling the ambient space, the adapted family is a basis. -/
theorem exists_adapted_basis (hK : Monotone K)
    (hdim : ∀ j, finrank F (K j) = j.val + 1) (hW : finrank F W = k) :
    ∃ b : Basis (Fin k) F W, ∀ j, K j = Submodule.span F (b '' Set.Iic j) := by
  obtain ⟨x, hx, hspan⟩ := exists_adapted_family hK hdim
  have htop : Submodule.span F (Set.range x) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hx, Fintype.card_fin, hW])
  refine ⟨Basis.mk hx htop.ge, ?_⟩
  rw [Basis.coe_mk]
  exact hspan

end Family

section Synthesis

variable [Fintype J] {x : J → W} {D : J → Submodule F (Module.Dual F V)}

/-- Put each covector in its own output direction and sum. -/
noncomputable def rowSynthesis (x : J → W) (D : J → Submodule F (Module.Dual F V)) :
    ((j : J) → D j) →ₗ[F] (V →ₗ[F] W) where
  toFun φ := ∑ j, (φ j).val.smulRight (x j)
  map_add' φ ψ := by
    ext v
    simp [LinearMap.sum_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a φ := by
    ext v
    simp [LinearMap.sum_apply, Finset.smul_sum, smul_smul]

theorem rowSynthesis_injective (hx : LinearIndependent F x) :
    Function.Injective (rowSynthesis x D) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro φ h
  funext j
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  have hz := LinearMap.congr_fun h v
  change (∑ i, (φ i).val.smulRight (x i)) v = 0 at hz
  rw [LinearMap.sum_apply] at hz
  exact Fintype.linearIndependent_iff.mp hx (fun i ↦ (φ i).val v) hz j

variable [LinearOrder J] {K : J → Submodule F W}

/-- The range is the full row span. The antitone condition allows every mixed
term with output direction `x i` and covector from a later row to be moved to row `i`. -/
theorem range_rowSynthesis (hspan : ∀ j, K j = Submodule.span F (x '' Set.Iic j))
    (hD : Antitone D) :
    LinearMap.range (rowSynthesis x D) = rowSpan K D := by
  apply le_antisymm
  · rintro _ ⟨φ, rfl⟩
    apply Submodule.sum_mem
    intro j _
    have hx : x j ∈ K j := by
      rw [hspan j]
      exact Submodule.subset_span ⟨j, le_rfl, rfl⟩
    exact Submodule.subset_span ⟨j, x j, hx, (φ j).val, (φ j).property, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, w, hw, ψ, hψ, rfl⟩
    rw [hspan j] at hw
    let B := LinearMap.range (rowSynthesis x D)
    refine Submodule.span_induction (p := fun y _ ↦ ψ.smulRight y ∈ B) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨i, hij, rfl⟩
      let φ : (a : J) → D a := Pi.single i ⟨ψ, hD hij hψ⟩
      refine ⟨φ, ?_⟩
      change (∑ a, (φ a).val.smulRight (x a)) = ψ.smulRight (x i)
      rw [Finset.sum_eq_single i]
      · simp [φ]
      · intro a _ hai
        ext v
        simp [φ, Pi.single_eq_of_ne hai]
      · simp
    · have hz : ψ.smulRight (0 : W) = 0 := by ext; simp
      rw [hz]
      exact B.zero_mem
    · intro a b _ _ ha hb
      have hadd : ψ.smulRight (a + b) = ψ.smulRight a + ψ.smulRight b := by
        ext
        simp [smul_add]
      rw [hadd]
      exact B.add_mem ha hb
    · intro c a _ ha
      have hsmul : ψ.smulRight (c • a) = c • ψ.smulRight a := by
        ext v
        exact smul_comm (ψ v) c a
      rw [hsmul]
      exact B.smul_mem _ ha

/-- Dimension formula for any finite adapted family. -/
theorem finrank_rowSpan_of_adapted [FiniteDimensional F V] (hx : LinearIndependent F x)
    (hspan : ∀ j, K j = Submodule.span F (x '' Set.Iic j)) (hD : Antitone D) :
    finrank F (rowSpan K D) = ∑ j, finrank F (D j) := by
  have : ∀ j, Module.Free F (D j) := fun j ↦ Module.Free.of_divisionRing F (D j)
  rw [← range_rowSynthesis hspan hD, LinearMap.finrank_range_of_inj (rowSynthesis_injective hx),
    Module.finrank_pi_fintype]

end Synthesis

/-- Dimension of the nested conormal span from the flag ranks alone. -/
theorem finrank_rowSpan {k : ℕ} [FiniteDimensional F V] [FiniteDimensional F W]
    {K : Fin k → Submodule F W} {D : Fin k → Submodule F (Module.Dual F V)}
    (hK : Monotone K) (hdim : ∀ j, finrank F (K j) = j.val + 1) (hD : Antitone D) :
    finrank F (rowSpan K D) = ∑ j, finrank F (D j) := by
  obtain ⟨x, hx, hspan⟩ := exists_adapted_family hK hdim
  exact finrank_rowSpan_of_adapted hx hspan hD

end ThreePlane
