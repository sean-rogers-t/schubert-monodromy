module

public import ThreeGlobal.ExchangeLROppositeFresh

/-!
# Dimension and support of the third-flag intersection

The map from the product of the blocks to their sum accounts for
overlaps. If the sum of their dimensions and the third step's dimension
is one more than the ambient dimension, a nonzero intersection forces
a direct sum. Conversely in the direct case the intersection is a line.
Each of its nonzero vectors uses every block of positive dimension.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.Opposite

open Module ThreePlane.Frame ThreePlane.Place

section Linear

variable {E J V : Type} [Field E] [AddCommGroup V] [Module E V] [Fintype J]
    {W : J → Submodule E V}

def assemble (W : J → Submodule E V) : (∀ i, W i) →ₗ[E] V where
  toFun v := ∑ i, (v i).val
  map_add' u v := by simp [Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum]

theorem assemble_single [DecidableEq J] (i : J) (v : W i) :
    assemble W (Pi.single i v) = v.val := by
  change ∑ j, ((Pi.single i v : ∀ k, W k) j).val = v.val
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), Pi.single_eq_same]
  intro j _ ne
  rw [Pi.single_eq_of_ne ne]
  rfl

theorem range_assemble (W : J → Submodule E V) :
    (assemble W).range = ⨆ i, W i := by
  classical
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    exact Submodule.sum_mem _ (fun i _ => (le_iSup W i) (v i).property)
  apply iSup_le
  intro i v hv
  exact ⟨Pi.single i (⟨v,hv⟩ : W i), assemble_single i _⟩

theorem assemble_rank [FiniteDimensional E V] (W : J → Submodule E V) :
    finrank E ↥(⨆ i, W i) + finrank E ↥(assemble W).ker = ∑ i, finrank E (W i) := by
  rw [← range_assemble, (assemble W).finrank_range_add_finrank_ker, finrank_pi_fintype]

theorem assemble_disjoint (inj : Function.Injective (assemble W))
    {i j : J} (ne : i ≠ j) : Disjoint (W i) (W j) := by
  classical
  apply Submodule.disjoint_def.mpr
  intro x hx hy
  have e : Pi.single i (⟨x,hx⟩ : W i) = Pi.single j (⟨x,hy⟩ : W j) :=
    inj ((assemble_single (W := W) i ⟨x,hx⟩).trans (assemble_single (W := W) j ⟨x,hy⟩).symm)
  have h := congrFun e i
  rw [Pi.single_eq_same, Pi.single_eq_of_ne ne] at h
  exact congrArg Subtype.val h

theorem assemble_independent (inj : Function.Injective (assemble W))
    {v : J → V} (hv : ∀ i, v i ∈ W i) (nz : ∀ i, v i ≠ 0) : LinearIndependent E v := by
  apply Fintype.linearIndependent_iff.mpr
  intro c h i
  let z : ∀ j, W j := fun j => ⟨c j • v j, (W j).smul_mem _ (hv j)⟩
  have e : z = 0 := inj (show assemble W z = assemble W 0 by rw [map_zero]; exact h)
  have eq : c i • v i = 0 := congrArg Subtype.val (congrFun e i)
  exact (smul_eq_zero.mp eq).resolve_right (nz i)

theorem assemble_components (inj : Function.Injective (assemble W))
    {v : J → V} (hv : ∀ i, v i ∈ W i) (z : ∀ i, W i)
    (h : assemble W z ∈ Submodule.span E (Set.range v)) :
    ∀ i, (z i).val ∈ Submodule.span E (Set.range v) := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp h
  let y : ∀ j, W j := fun j => ⟨c j • v j, (W j).smul_mem _ (hv j)⟩
  have e : y = z := inj hc
  rw [← e]
  exact fun i => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

end Linear

variable {K ι J : Type} [Field K] [CharZero K] [Fintype ι] [Fintype J]
    {n u : ℕ} {t : ι} {W : J → Space K ι n}

theorem direct_of_meeting (stable : ∀ i, Stable t (W i))
    (total : (∑ i, finrank (Generic K ι n) (W i)) + u = n+1)
    {x : Fin n → Generic K ι n} (hx : x ∈ ⨆ i, W i)
    (hc : x ∈ flag (geometricCell K ι n t) u) (ne : x ≠ 0) :
    Function.Injective (assemble W) := by
  have h := (stable_iSup stable).meeting_bound hx hc ne
  have r := assemble_rank W
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  omega

theorem meeting_line (stable : ∀ i, Stable t (W i))
    (total : (∑ i, finrank (Generic K ι n) (W i)) + u = n+1) (bound : u ≤ n)
    (inj : Function.Injective (assemble W)) :
    finrank (Generic K ι n) ↥((⨆ i, W i) ⊓ flag (geometricCell K ι n t) u) = 1 := by
  have r := assemble_rank W
  rw [LinearMap.ker_eq_bot.mpr inj, finrank_bot] at r
  have h := Submodule.finrank_sup_add_finrank_inf_eq (⨆ i, W i) (flag (geometricCell K ι n t) u)
  rw [flag_dim, min_eq_left bound] at h
  have l := Submodule.finrank_le ((⨆ i, W i) ⊔ flag (geometricCell K ι n t) u)
  rw [finrank_pi, Fintype.card_fin] at l
  have meet : ¬ Disjoint (⨆ i, W i) (flag (geometricCell K ι n t) u) := by
    rw [disjoint_iff, ← Submodule.finrank_eq_zero]
    omega
  rw [(stable_iSup stable).transverse meet, finrank_top, finrank_pi, Fintype.card_fin] at h
  omega

theorem meeting_components (stable : ∀ i, Stable t (W i))
    (total : (∑ i, finrank (Generic K ι n) (W i)) + u = n+1)
    (pos : ∀ i, 0 < finrank (Generic K ι n) (W i))
    (z : ∀ i, W i) (hc : assemble W z ∈ flag (geometricCell K ι n t) u)
    (ne : assemble W z ≠ 0) (r : J) : (z r).val ≠ 0 := by
  classical
  intro bad
  let U : J → Space K ι n := fun i => if i = r then ⊥ else W i
  have good (i : J) : Stable t (U i) := by
    unfold U
    split
    · exact stable_bot
    exact stable i
  have mem : assemble W z ∈ ⨆ i, U i := by
    apply Submodule.sum_mem
    intro i _
    apply le_iSup U i
    by_cases e : i = r
    · subst i; rw [bad]; exact Submodule.zero_mem _
    simpa only [U, ite_eq_right e] using (z i).property
  have strict : ∑ i, finrank (Generic K ι n) (U i) < ∑ i, finrank (Generic K ι n) (W i) := by
    refine Finset.sum_lt_sum (fun i _ => Submodule.finrank_mono ?_) ⟨r,Finset.mem_univ _,?_⟩
    · unfold U; split <;> simp
    rw [show U r = ⊥ from ite_eq_left rfl, finrank_bot]
    exact pos r
  have h := (stable_iSup good).meeting_bound mem hc ne
  have g := assemble_rank U
  omega

end ThreePlane.Compute.Opposite
