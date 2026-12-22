module

public import Schubert.Incidence

@[expose] public section

/-!
# Constructing infinitely many solutions through a fixed subspace

Fix P of dimension k − 1. Each condition missed by P becomes a linear
condition on the last vector. If the simultaneous linear conditions leave
two directions modulo P, there is an injection from the field into the
actual solution set. This is a pointwise argument, even over a finite field.
-/

open Module
namespace Schubert.Family

variable {𝕜 V ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
  {P T U : Submodule 𝕜 V}

theorem meets_extension {x : V} (hx : x ∉ P) (h : Meets P U ∨ x ∈ P ⊔ U) :
    Meets (P ⊔ Submodule.span 𝕜 {x}) U := by
  rcases h with ⟨y, hy, hp, hn⟩ | h
  · exact ⟨y, hy, Submodule.mem_sup_left hp, hn⟩
  obtain ⟨p,hp,y,hy,he⟩ := Submodule.mem_sup.mp h
  have hn : y ≠ 0 := by
    intro hz
    rw [hz, add_zero] at he
    exact hx (he ▸ hp)
  refine ⟨y, hy, ?_, hn⟩
  have hm : x ∈ P ⊔ Submodule.span 𝕜 {x} :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hh := (P ⊔ Submodule.span 𝕜 {x} : Submodule 𝕜 V).sub_mem hm
    (Submodule.mem_sup_left hp)
  rwa [show x - p = y by rw [← he, add_sub_cancel_left]] at hh

private theorem outside {e z : V} (he : e ∉ P)
    (hz : z ∉ P ⊔ Submodule.span 𝕜 {e}) (t : 𝕜) :
    e + t • z ∉ P := by
  intro hin
  by_cases ht : t = 0
  · exact he (by simpa [ht] using hin)
  apply hz
  apply (Submodule.smul_mem_iff _ ht).mp
  exact Submodule.mem_sup.mpr ⟨_, hin, -e, Submodule.mem_span_singleton.mpr
    ⟨-1, by simp⟩, by rw [add_right_comm, add_neg_cancel, zero_add]⟩

private theorem outside_member {e z : V} (he : e ∉ P)
    (hz : z ∉ P ⊔ Submodule.span 𝕜 {e}) (t : 𝕜) :
    z ∉ P ⊔ Submodule.span 𝕜 {e + t • z} := by
  intro h
  obtain ⟨a,ha,b,hb,eq⟩ := Submodule.mem_sup.mp h
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hb
  by_cases hc : 1 - c * t = 0
  · have hm := sub_eq_zero.mp hc
    rw [smul_add, smul_smul, ← hm, one_smul, ← add_assoc, add_eq_right] at eq
    have hne : c ≠ 0 := by intro hw; simp [hw] at hm
    apply he
    apply (P.smul_mem_iff hne).mp
    rw [eq_neg_of_add_eq_zero_right eq]
    exact P.neg_mem ha
  apply hz
  apply (Submodule.smul_mem_iff _ hc).mp
  refine Submodule.mem_sup.mpr ⟨a, ha, _, Submodule.mem_span_singleton.mpr ⟨c,rfl⟩, ?_⟩
  rw [sub_smul, one_smul, eq_sub_iff_add_eq]
  rwa [smul_add, smul_smul, ← add_assoc] at eq

variable [FiniteDimensional 𝕜 V]

/-- An affine line of distinct solutions, with all inputs fixed. -/
theorem injection (K : ι → Submodule 𝕜 V) (hPT : P ≤ T)
    (hr : finrank 𝕜 P + 2 ≤ finrank 𝕜 T)
    (conditions : ∀ i, Meets P (K i) ∨ T ≤ P ⊔ K i) :
    Nonempty (𝕜 ↪ Solutions (finrank 𝕜 P + 1) K) := by
  obtain ⟨e, het, he⟩ := exists_mem_notMem_of_lt
    (lt_of_le_of_ne hPT (by intro h; rw [h] at hr; omega))
  have hu : P ⊔ Submodule.span 𝕜 {e} ≤ T :=
    sup_le hPT ((Submodule.span_singleton_le_iff_mem _ _).mpr het)
  have hne : P ⊔ Submodule.span 𝕜 {e} ≠ T := by
    intro h
    rw [← h, Submodule.finrank_sup_span_singleton he] at hr
    omega
  obtain ⟨z,hzt,hz⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne hu hne)
  let member (t : 𝕜) : Solutions (finrank 𝕜 P + 1) K :=
    ⟨P ⊔ Submodule.span 𝕜 {e + t • z},
      Submodule.finrank_sup_span_singleton (outside he hz t),
      fun i => meets_extension (outside he hz t) ((conditions i).imp_right
        (fun h => h (T.add_mem het (T.smul_mem t hzt))))⟩
  refine ⟨⟨member, ?_⟩⟩
  intro t s heq
  by_contra hts
  have ht : e + t • z ∈ (member t).val :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  rw [heq] at ht
  have hs : e + s • z ∈ (member s).val :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hm := (member s).val.sub_mem ht hs
  rw [add_sub_add_left_eq_sub, ← sub_smul] at hm
  exact outside_member he hz s (((member s).val.smul_mem_iff (sub_ne_zero.mpr hts)).mp hm)

end Schubert.Family
