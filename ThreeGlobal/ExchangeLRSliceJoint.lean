module

public import ThreeGlobal.ExchangeLRSliceFixed
public import ThreeGlobal.ExchangeLRDiagGraph
public import Mathlib.Analysis.SpecificLimits.Normed

/-! An independent pair of flag groups stays independent along a sequence approaching zero. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Slice

open Module ThreePlane.Frame ThreePlane.Duality ThreePlane.Bridge ThreePlane.Exchange
open Diag PairSystem
variable {ι κ : Type} {k n m : ℕ} {F : ι → Mat n n} {a : ι → Fin k → ℕ}

open Tangent Filter Topology
variable {G : κ → Mat n n} {b : κ → Fin k → ℕ} {t : ℂ} {X Y : Mat n k}

theorem joint [Finite ι] [Finite κ] :
    ∃ (F : ι → Mat n n) (G : κ → Mat n n), Free (Sum.elim F G) ∧ Free F ∧ Free G := by
  let : Uncountable ℂ := Cardinal.aleph0_lt_mk_iff.mp (by
    rw [Cardinal.mk_complex]
    exact Cardinal.cantor _)
  obtain ⟨x,hx⟩ := Obstruction.fresh ((ι ⊕ κ) × Fin n × Fin n)
    (infinite_trdeg (K := ℚ) (L := ℂ))
  let B : (ι ⊕ κ) → Mat n n := fun i => Matrix.of fun r j => x (i,j,r)
  refine ⟨B ∘ Sum.inl,B ∘ Sum.inr,?_,?_,?_⟩
  · have h : Sum.elim (B ∘ Sum.inl) (B ∘ Sum.inr) = B := by funext i; cases i <;> rfl
    rw [h]
    exact hx
  · exact hx.comp (fun z : ι × Fin n × Fin n => (Sum.inl z.1,z.2))
      (by rintro ⟨i,t⟩ ⟨j,s⟩ h; simpa using h)
  exact hx.comp (fun z : κ × Fin n × Fin n => (Sum.inr z.1,z.2))
      (by rintro ⟨i,t⟩ ⟨j,s⟩ h; simpa using h)

theorem scaled_free [Finite ι] [Finite κ] (h : Free (Sum.elim F G))
    (c : ℚ) (ne : c ≠ 0) : Free (Sum.elim F (fun i => scale (algebraMap ℚ ℂ c) (G i))) := by
  let s := Sum.elim F (fun i => scale (algebraMap ℚ ℂ c) (G i))
  let E := IntermediateField.adjoin ℚ (Set.range (entries s))
  have mem (j) : entries s j ∈ E :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self _)
  apply free_pull (x := entries (Sum.elim F G)) h
  rintro ⟨i|i,j,r⟩
  · exact mem (.inl i,j,r)
  have u : (algebraMap ℚ ℂ c)^r.val ≠ 0 := pow_ne_zero _
    ((map_ne_zero_iff _ (algebraMap ℚ ℂ).injective).mpr ne)
  have e := E.mul_mem (E.inv_mem (E.pow_mem (E.algebraMap_mem c) r.val)) (mem (.inr i,j,r))
  change (algebraMap ℚ ℂ c ^ r.val)⁻¹ *
    (algebraMap ℚ ℂ c ^ r.val * G i r j) ∈ E at e
  rw [inv_mul_cancel_left₀ u] at e
  exact e

theorem near_free [Finite ι] [Finite κ] (h : Free (Sum.elim F G))
    {P : ℂ → Prop} (e : ∀ᶠ t in 𝓝 (0 : ℂ), t ≠ 0 → P t) :
    ∃ t : ℂ, Free (Sum.elim F (fun i => scale t (G i))) ∧ P t := by
  have lim : Tendsto (fun k : ℕ => (1/2 : ℂ)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
  obtain ⟨k,hk⟩ := (lim.eventually e).exists
  have f := scaled_free h ((1/2 : ℚ)^k) (pow_ne_zero _ (div_ne_zero one_ne_zero two_ne_zero))
  rw [map_pow,map_div₀,map_one,map_ofNat] at f
  exact ⟨_,f,hk (pow_ne_zero _ (div_ne_zero one_ne_zero two_ne_zero))⟩

end ThreePlane.Compute.LR.Slice
