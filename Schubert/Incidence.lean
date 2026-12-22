module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Incidence and linear quotients

A point of the Grassmannian is represented by its subspace, not by a choice of
matrix. A special Schubert condition asks for a *nonzero* intersection. This
file checks the effect of quotienting by a prescribed subspace, over any field.
The equivalences are of solution sets, without scheme or topology assertions.
-/

noncomputable section
open Module
namespace Schubert

variable {𝕜 V W ι : Type*} [Field 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]

/-- The special Schubert incidence condition. -/
def Meets (H U : Submodule 𝕜 V) : Prop :=
  ∃ x ∈ U, x ∈ H ∧ x ≠ 0

/-- The k-planes meeting all the indicated inputs. -/
abbrev Solutions (k : ℕ) (U : ι → Submodule 𝕜 V) :=
  {H : Submodule 𝕜 V // finrank 𝕜 H = k ∧ ∀ i, Meets H (U i)}

/-- A plane containing a specified subspace and meeting the remaining inputs. -/
abbrev Through (P : Submodule 𝕜 V) (k : ℕ) (U : ι → Submodule 𝕜 V) :=
  {H : Submodule 𝕜 V // finrank 𝕜 H = k ∧ P ≤ H ∧ ∀ i, Meets H (U i)}

/-- Meeting the line of a prescribed nonzero vector forces the entire line. -/
theorem meets_line_iff (H : Submodule 𝕜 V) {v : V} (hv : v ≠ 0) :
    Meets H (Submodule.span 𝕜 {v}) ↔ Submodule.span 𝕜 {v} ≤ H := by
  constructor
  · rintro ⟨x, hx, hH, hne⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have ha : a ≠ 0 := by rintro rfl; exact hne (zero_smul _ _)
    rw [Submodule.span_singleton_le_iff_mem]
    simpa only [inv_smul_smul₀ ha] using H.smul_mem a⁻¹ hH
  · exact fun h => ⟨v, Submodule.mem_span_singleton_self v,
      h (Submodule.mem_span_singleton_self v), hv⟩

/-- The full condition survives projection if the input misses the kernel.
The reverse implication explicitly lifts the same intersection vector. -/
theorem meets_map_iff (q : V →ₗ[𝕜] W) {H U : Submodule 𝕜 V}
    (contains : LinearMap.ker q ≤ H) (avoids : Disjoint U (LinearMap.ker q)) :
    Meets (H.map q) (U.map q) ↔ Meets H U := by
  constructor
  · rintro ⟨y, hy, hyH, hne⟩
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    have hm : x ∈ (H.map q).comap q := hyH
    rw [Submodule.comap_map_eq_self contains] at hm
    exact ⟨x, hx, hm, fun h => hne (h ▸ q.map_zero)⟩
  · rintro ⟨x, hx, hH, hne⟩
    exact ⟨q x, Submodule.mem_map.mpr ⟨x, hx, rfl⟩,
      Submodule.mem_map.mpr ⟨x, hH, rfl⟩,
      fun hz => hne (Submodule.disjoint_def.mp avoids x hx (LinearMap.mem_ker.mpr hz))⟩

/-- Rank-nullity on H with the kernel already contained in H. -/
theorem plane_dimension [FiniteDimensional 𝕜 V] (q : V →ₗ[𝕜] W)
    {H : Submodule 𝕜 V} (h : LinearMap.ker q ≤ H) :
    finrank 𝕜 (H.map q) + finrank 𝕜 (LinearMap.ker q) = finrank 𝕜 H := by
  have e := (q.comp H.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
    (Submodule.comapSubtypeEquivOfLe h).finrank_eq] at e
  exact e

/-- The solution-set version of removing any number of fixed points.
The inverse is inverse image, not the image of an arbitrary section. -/
def quotientSolutions [FiniteDimensional 𝕜 V] (q : V →ₗ[𝕜] W)
    (surj : Function.Surjective q) (k : ℕ) (U : ι → Submodule 𝕜 V)
    (avoids : ∀ i, Disjoint (U i) (LinearMap.ker q)) :
    Through (LinearMap.ker q) (k + finrank 𝕜 (LinearMap.ker q)) U ≃
      Solutions k (fun i => (U i).map q) where
  toFun H := ⟨H.val.map q, Nat.add_right_cancel
    ((plane_dimension q H.property.2.1).trans H.property.1),
    fun i => (meets_map_iff q H.property.2.1 (avoids i)).mpr (H.property.2.2 i)⟩
  invFun T := ⟨T.val.comap q, by
      rw [← plane_dimension q (LinearMap.ker_le_comap q),
        Submodule.map_comap_eq_of_surjective surj, T.property.1],
    LinearMap.ker_le_comap q, fun i => by
      apply (meets_map_iff q (LinearMap.ker_le_comap q) (avoids i)).mp
      rw [Submodule.map_comap_eq_of_surjective surj]
      exact T.property.2 i⟩
  left_inv H := Subtype.ext (Submodule.comap_map_eq_self H.property.2.1)
  right_inv T := Subtype.ext (Submodule.map_comap_eq_of_surjective surj T.val)

end Schubert
