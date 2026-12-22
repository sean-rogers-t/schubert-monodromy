module

public import Schubert.PenSimple

@[expose] public section

noncomputable section
namespace Schubert.PenSimple

universe u
variable {k K J α β ι U V : Type u} [Field k] [Field K]

/-!
# A polynomial test for failure of augmented surjectivity

A linear map together with one direction fails to span its target exactly
when a functional vanishes on both. A vector paired to one with the
functional witnesses that it is nonzero.
-/

open Matrix

variable [Fintype U] [Fintype V] [DecidableEq U]

def obstruction {A : Type u} [CommRing A] (M : (U → A) →ₗ[A] (V → A))
    (d l c : V → A) : Option (Option U) → A
  | none => c ⬝ᵥ l - 1
  | some none => d ⬝ᵥ l
  | some (some i) => M (Pi.single i 1) ⬝ᵥ l

omit [Fintype U] in
theorem map_obstruction {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (M : (U → A) →ₗ[A] (V → A)) (N : (U → B) →ₗ[B] (V → B))
    (h : ∀ u, f ∘ M u = N (f ∘ u)) (d l c : V → A) :
    f ∘ obstruction M d l c = obstruction N (f ∘ d) (f ∘ l) (f ∘ c) := by
  have dot (x : V → A) : f (x ⬝ᵥ l) = (f ∘ x) ⬝ᵥ (f ∘ l) := by
    simp only [dotProduct, map_sum, map_mul, Function.comp_def]
  funext i
  rcases i with _ | (_ | i)
  · simp only [Function.comp_apply, obstruction, map_sub, dot, map_one]
  · exact dot d
  · have eq : f ∘ (Pi.single i 1 : U → A) = Pi.single i 1 := by
      funext j
      by_cases hj : j = i <;> simp [hj]
    rw [Function.comp_apply, obstruction, dot, h, eq, obstruction]

private theorem decompose {I : Type u} [Fintype I] [DecidableEq I] (x : I → K) :
    ∑ i, x i • (Pi.single i 1 : I → K) = x := by
  simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using (Pi.basisFun K I).sum_repr x

theorem no_obstruction (M : (U → K) →ₗ[K] (V → K)) (d : V → K) :
    (∀ l c, obstruction M d l c ≠ 0) ↔
      ∀ u : V → K, ∃ (w : U → K) (s : K), M w = u + s • d := by
  classical
  constructor
  · intro h u
    let A := M.coprod (LinearMap.toSpanSingleton K _ d)
    by_cases hu : u ∈ LinearMap.range A
    · obtain ⟨⟨w, s⟩, he⟩ := hu
      change M w + s • d = u at he
      exact ⟨w, -s, by rw [← he, neg_smul, add_neg_cancel_right]⟩
    obtain ⟨L, hL, kill⟩ := Submodule.exists_le_ker_of_notMem hu
    let l := fun i => L (Pi.single i 1)
    have dot (x) : x ⬝ᵥ l = L x := by
      have H := congrArg L (decompose x)
      simpa only [map_sum, map_smul, smul_eq_mul, dotProduct, l] using H
    exfalso
    apply h l ((L u)⁻¹ • u)
    funext i
    rcases i with _ | (_ | i)
    · rw [obstruction, dot, map_smul, smul_eq_mul, inv_mul_cancel₀ hL, sub_self]; rfl
    · rw [obstruction, dot]
      exact kill (show d ∈ LinearMap.range A from
        ⟨(0, 1), by simp [A]⟩)
    · rw [obstruction, dot]
      exact kill (show M (Pi.single i 1) ∈ LinearMap.range A from
        ⟨(Pi.single i 1, 0), by simp [A]⟩)
  · intro h l c bad
    have norm : c ⬝ᵥ l = 1 := sub_eq_zero.mp (congrFun bad none)
    have hd : d ⬝ᵥ l = 0 := congrFun bad (some none)
    have hm (i : U) : M (Pi.single i 1) ⬝ᵥ l = 0 := congrFun bad (some (some i))
    obtain ⟨w, s, hw⟩ := h c
    have hz : M w ⬝ᵥ l = 0 := by
      rw [← decompose w, map_sum]
      simp only [map_smul, sum_dotProduct, smul_dotProduct, hm, smul_zero, Finset.sum_const_zero]
    rw [hw, add_dotProduct, norm, smul_dotProduct, hd, smul_zero, add_zero] at hz
    exact one_ne_zero hz

end Schubert.PenSimple

