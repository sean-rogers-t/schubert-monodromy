module

public import Schubert.IntersectionRank
public import Mathlib.LinearAlgebra.Dimension.RankNullity

@[expose] public section

/-!
# Full column rank at every transverse solution

A common subspace containing the intersections already controls the
solution velocities. Its dimension therefore bounds the number of
independent conditions, even if it is smaller than the solution plane.
-/

noncomputable section
namespace Schubert.Staircase
open Module Intrinsic

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  {H F : Submodule K V} {P : ι → Submodule K V}

def restrictions (h : ∀ i, H ⊓ P i ≤ F) :
    (F →ₗ[K] V ⧸ H) →ₗ[K] (∀ i, (H ⊓ P i : Submodule K V) →ₗ[K] V ⧸ (H ⊔ P i : Submodule K V)) where
  toFun T i := (Submodule.factor (show H ≤ H ⊔ P i from le_sup_left)).comp
    (T.comp (Submodule.inclusion (h i)))
  map_add' T S := by
    funext i
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply,LinearMap.add_apply,Pi.add_apply,map_add]
  map_smul' c T := by
    funext i
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply,LinearMap.smul_apply,Pi.smul_apply,map_smul,
      RingHom.id_apply]

theorem restrictions_surjective (h : ∀ i, H ⊓ P i ≤ F) (reg : Regular H P) :
    Function.Surjective (restrictions h) := by
  intro y
  obtain ⟨T,rfl⟩ := intersectionMap_surjective reg y
  obtain ⟨L,hL⟩ := T.exists_extend
  refine ⟨L.comp F.subtype,funext fun i => LinearMap.ext fun x => ?_⟩
  exact congrArg (Submodule.factor (show H ≤ H ⊔ P i from le_sup_left))
    (DFunLike.congr_fun hL ⟨x.val,x.property.1⟩)

variable [FiniteDimensional K V]

theorem extend_dim (F : Submodule K V) (k : ℕ) (lo : finrank K F ≤ k)
    (hi : k ≤ finrank K V) : ∃ H : Submodule K V, F ≤ H ∧ finrank K H = k := by
  induction k,lo using Nat.le_induction with
  | base => exact ⟨F,le_rfl,rfl⟩
  | succ j _ ih =>
    obtain ⟨H,hF,d⟩ := ih (by omega)
    obtain ⟨x,hx⟩ := H.exists_of_finrank_lt (by omega)
    have h : x ∉ H := by simpa using hx 1 one_ne_zero
    exact ⟨H ⊔ Submodule.span K {x},hF.trans le_sup_left,
      by rw [Submodule.finrank_sup_span_singleton h,d]⟩

variable [Fintype ι] {k m : ℕ} {a : ι → ℕ}

theorem weighted_bound (h : ∀ i, H ⊓ P i ≤ F) (reg : Regular H P)
    (meets : ∀ i, Meets H (P i)) (ambient : finrank K V = k + m)
    (sol : finrank K H = k) (rank : ∀ i, finrank K (P i) + a i = m + 1) :
    ∑ i, a i ≤ finrank K F * m := by
  have count := LinearMap.finrank_le_finrank_of_surjective (restrictions_surjective h reg)
  have quotient : finrank K (V ⧸ H) = m := by
    have := H.finrank_quotient_add_finrank
    omega
  simp only [finrank_pi_fintype,finrank_linearMap,quotient] at count
  refine le_trans (Finset.sum_le_sum ?_) count
  intro j _
  obtain ⟨x,hp,hh,hx⟩ := meets j
  have pos : 0 < finrank K (H ⊓ P j : Submodule K V) :=
    finrank_pos_iff_exists_ne_zero.mpr ⟨⟨x,hh,hp⟩,fun h => hx (congrArg Subtype.val h)⟩
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ pos)
  have := H.finrank_sup_add_finrank_inf_eq (P j)
  have := (H ⊔ P j : Submodule K V).finrank_quotient_add_finrank
  have := rank j
  omega

variable (hm : 0 < m) (ambient : finrank K V = k + m)
  (rank : ∀ i, finrank K (P i) + a i = m + 1) (total : ∑ i, a i = k * m)
  (reg : ∀ H : Solutions k P, Regular H.val P)

include hm ambient rank total reg in
theorem rank_exact (X : ι → V) (nz : ∀ i, X i ≠ 0) (mem : ∀ i, X i ∈ P i)
    (low : finrank K (Submodule.span K (Set.range X)) ≤ k) :
    finrank K (Submodule.span K (Set.range X)) = k := by
  let R := Submodule.span K (Set.range X)
  obtain ⟨H,le,d⟩ := extend_dim R k low (by omega)
  have hr (i : ι) : X i ∈ R := Submodule.subset_span ⟨i,rfl⟩
  have meets (i : ι) : Meets H (P i) := ⟨X i,mem i,le (hr i),nz i⟩
  have regular := reg ⟨H,d,meets⟩
  have lines := regular_lines regular meets ambient d rank total
  have cover (i : ι) : H ⊓ P i ≤ R := by
    have eq : Submodule.span K {X i} = H ⊓ P i :=
      Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨le (hr i),mem i⟩)
        (by rw [finrank_span_singleton (nz i),lines])
    rw [← eq]
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr (hr i)
  have bound := weighted_bound cover regular meets ambient d rank
  rw [total] at bound
  exact le_antisymm low (Nat.le_of_mul_le_mul_right bound hm)

end Schubert.Staircase
