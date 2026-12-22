module

public import Schubert.Pencil

@[expose] public section

/-!
# The image family is an affine chart of the whole pencil

In a finite dimensional vector space over an arbitrary field, write
A = U ∩ ker φ and choose e in U with φ e = 1. For z outside U the
moving input is A + 𝕜(e + t z). Every intermediate subspace of the
specified rank is either the member at infinity or has a unique
finite parameter. All assertions concern vector subspaces.
-/

noncomputable section
open Module
namespace Schubert.Pencil

variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
  {U : Submodule 𝕜 V} {φ : V →ₗ[𝕜] 𝕜} {e z : V}

theorem chart_eq (he : e ∈ U) (hφ : φ e = 1) (z : V) (t : 𝕜) :
    U.map (move z φ t) = (U ⊓ LinearMap.ker φ) ⊔
      Submodule.span 𝕜 {e + t • z} := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine Submodule.mem_sup.mpr ⟨x - φ x • e,
      ⟨U.sub_mem hx (U.smul_mem _ he), LinearMap.mem_ker.mpr ?_⟩,
      φ x • (e + t • z), Submodule.mem_span_singleton.mpr ⟨_, rfl⟩, ?_⟩
    · simp [hφ]
    · rw [smul_add, ← add_assoc, sub_add_cancel, move_apply]
  · apply sup_le
    · intro x hx
      exact ⟨x, hx.1, by rw [move_apply, LinearMap.mem_ker.mp hx.2, zero_smul, add_zero]⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨e, he, by rw [move_apply, hφ, one_smul]⟩

theorem base_eq (he : e ∈ U) (hφ : φ e = 1) :
    U = (U ⊓ LinearMap.ker φ) ⊔ Submodule.span 𝕜 {e} := by
  have h : move (0 : V) φ 0 = LinearMap.id := by ext; simp
  simpa [h] using chart_eq he hφ (0 : V) 0

theorem outside_move (hz : z ∉ U) (φ : V →ₗ[𝕜] 𝕜) (t : 𝕜) :
    z ∉ U.map (move z φ t) := by
  rintro ⟨x,hx,eq⟩
  rw [move_apply, smul_smul] at eq
  have hx' : (1 - φ x * t) • z = x := by
    rw [sub_smul, one_smul, sub_eq_iff_eq_add]
    exact eq.symm
  by_cases hc : 1 - φ x * t = 0
  · rw [hc, zero_smul] at hx'
    have : x = 0 := hx'.symm
    simp [this] at hc
  · exact hz ((U.smul_mem_iff hc).mp (by rw [hx']; exact hx))

theorem chart_injective (he : e ∈ U) (hφ : φ e = 1) (hz : z ∉ U) :
    Function.Injective (fun t => U.map (move z φ t)) := by
  have hm (t : 𝕜) : e + t • z ∈ U.map (move z φ t) :=
    ⟨e, he, by rw [move_apply, hφ, one_smul]⟩
  intro t s eq
  change U.map (move z φ t) = U.map (move z φ s) at eq
  by_contra hts
  have h : (t - s) • z ∈ U.map (move z φ s) := by
    have ht := hm t
    rw [eq] at ht
    rw [sub_smul]
    simpa only [add_sub_add_left_eq_sub] using (U.map (move z φ s)).sub_mem ht (hm s)
  exact outside_move hz φ s ((Submodule.smul_mem_iff _ (sub_ne_zero.mpr hts)).mp h)

variable [FiniteDimensional 𝕜 V]

theorem chart_rank (he : e ∈ U) (hφ : φ e = 1) (hz : z ∉ U) (t : 𝕜) :
    finrank 𝕜 (U.map (move z φ t)) = finrank 𝕜 (U ⊓ LinearMap.ker φ : Submodule 𝕜 V) + 1 := by
  rw [chart_eq he hφ]
  apply Submodule.finrank_sup_span_singleton
  intro hin
  by_cases ht : t = 0
  · have hh := LinearMap.mem_ker.mp hin.2
    simp [ht, hφ] at hh
  · have hw := U.sub_mem hin.1 he
    rw [add_sub_cancel_left] at hw
    exact hz ((U.smul_mem_iff ht).mp hw)

/-- Every intermediate space of the required dimension occurs. The last
disjunct specifies a unique finite parameter, while the first gives infinity. -/
theorem chart_exhausts (he : e ∈ U) (hφ : φ e = 1) (hz : z ∉ U)
    {T : Submodule 𝕜 V} (hA : U ⊓ LinearMap.ker φ ≤ T)
    (hB : T ≤ U ⊔ Submodule.span 𝕜 {z})
    (hd : finrank 𝕜 T = finrank 𝕜 (U ⊓ LinearMap.ker φ : Submodule 𝕜 V) + 1) :
    T = (U ⊓ LinearMap.ker φ) ⊔ Submodule.span 𝕜 {z} ∨
      ∃! t : 𝕜, T = U.map (move z φ t) := by
  by_cases hzt : z ∈ T
  · left
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · exact sup_le hA ((Submodule.span_singleton_le_iff_mem _ _).mpr hzt)
    · exact (Submodule.finrank_sup_span_singleton (show z ∉ U ⊓ LinearMap.ker φ from fun h => hz h.1)).trans hd.symm
  right
  have hlt : U ⊓ LinearMap.ker φ < T := lt_of_le_of_ne hA (by
    intro h
    rw [h] at hd
    exact Nat.ne_of_lt (Nat.lt_succ_self _) hd)
  obtain ⟨w,hw,hwA⟩ := exists_mem_notMem_of_lt hlt
  obtain ⟨u,hu,l,hl,eq⟩ := Submodule.mem_sup.mp (hB hw)
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hl
  subst w
  have hc : φ u ≠ 0 := by
    intro h
    have hbase : u ∈ U ⊓ LinearMap.ker φ := ⟨hu, LinearMap.mem_ker.mpr h⟩
    have hv := T.sub_mem hw (hA hbase)
    rw [add_sub_cancel_left] at hv
    by_cases hn : d = 0
    · exact hwA (by simpa [hn] using hbase)
    · exact hzt ((T.smul_mem_iff hn).mp hv)
  let t := (φ u)⁻¹ * d
  have hchosen : T = U.map (move z φ t) := by
    symm
    refine Submodule.eq_of_le_of_finrank_eq ?_ ((chart_rank he hφ hz t).trans hd.symm)
    rw [chart_eq he hφ]
    refine sup_le hA ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
    have ha : u - φ u • e ∈ U ⊓ LinearMap.ker φ :=
      ⟨U.sub_mem hu (U.smul_mem _ he), LinearMap.mem_ker.mpr (by simp [hφ])⟩
    apply (T.smul_mem_iff hc).mp
    rw [smul_add, smul_smul, show φ u * t = d from mul_inv_cancel_left₀ hc d]
    have hh := T.sub_mem hw (hA ha)
    rw [sub_sub_eq_add_sub, add_right_comm, add_assoc, add_sub_cancel_left] at hh
    exact hh
  exact ⟨t, hchosen, fun s hs => chart_injective he hφ hz (hs.symm.trans hchosen)⟩

/-- The finite chart is exactly the intermediate spaces missing z. -/
theorem finite_chart_iff (he : e ∈ U) (hφ : φ e = 1) (hz : z ∉ U)
    (T : Submodule 𝕜 V) :
    (∃! t : 𝕜, T = U.map (move z φ t)) ↔
      U ⊓ LinearMap.ker φ ≤ T ∧ T ≤ U ⊔ Submodule.span 𝕜 {z} ∧
      finrank 𝕜 T = finrank 𝕜 (U ⊓ LinearMap.ker φ : Submodule 𝕜 V) + 1 ∧ z ∉ T := by
  constructor
  · rintro ⟨t, rfl, _⟩
    refine ⟨?_, ?_, chart_rank he hφ hz t, outside_move hz φ t⟩
    · rw [chart_eq he hφ]
      exact le_sup_left
    · rintro _ ⟨x, hx, rfl⟩
      rw [move_apply, smul_smul]
      exact Submodule.mem_sup.mpr ⟨x, hx, _, Submodule.mem_span_singleton.mpr ⟨_, rfl⟩, rfl⟩
  · rintro ⟨hA, hB, hd, hn⟩
    rcases chart_exhausts he hφ hz hA hB hd with hinf | h
    · rw [hinf] at hn
      exact (hn (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))).elim
    · exact h

end Schubert.Pencil
