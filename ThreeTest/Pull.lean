module

public import ThreeCover.Total

/-!
A nonzero tangent to any closed subscheme through a solution supplies
criticality and the second-order obstruction in the containing chart.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Frame

open Cover LocalLength Affine Module

variable {K L F ι : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]
  [Field F] [Fintype ι] {n k m : ℕ} {a : ι → Fin k → ℕ}
  {g : ι → Frame L (Fin n)} {H : Submodule L (Fin n → L)}
  {B : Type*} [CommRing B] [Algebra L B]
  {π : B →ₐ[L] L} {v : B →ₗ[L] L}

theorem Solution.pull_conditions (h : Solution g a m H) (r : Retraction H)
    (p : Shape a n m) (w : Positive F a n m) (d : Divisorial K g) (hk : k ≤ 3)
    (φ : Solution.ringAt r g a m →ₐ[L] B) (hφ : Function.Surjective φ)
    (he : π.comp φ = h.pointAt r) (hv : First π v) (hn : v ≠ 0) :
    Critical H (steps g a m) ∧
    Spans (π.comp φ) (v.comp φ.toLinearMap) ∧
    (¬∃ e, Second (π.comp φ) (v.comp φ.toLinearMap) e) ∧
    ∀ Λ : Solution.ringAt r g a m →ₐ[L] L, Λ ≠ π.comp φ → ∀ f, First Λ f → f = 0 := by
  have hf : First (h.pointAt r) (v.comp φ.toLinearMap) := by
    rw [← he]
    intro x y
    change v (φ (x * y)) = π (φ x) * v (φ y) + v (φ x) * π (φ y)
    rw [map_mul, hv]
  have hne : v.comp φ.toLinearMap ≠ 0 := by
    intro heq
    apply hn
    ext y
    obtain ⟨x,rfl⟩ := hφ y
    exact DFunLike.congr_fun heq x
  obtain ⟨T,hT⟩ := (h.chartAt r).realizes (v.comp φ.toLinearMap)
  have hc : Critical H (steps g a m) := ⟨T, (h.equationsAt r).critical p d h hT hf hne⟩
  rw [he]
  exact ⟨hc, fun _ hu => (h.equationsAt r).scalar p d h hf hne hu,
    no_second (h.equationsAt r) p w d hk h hf hne, h.unique_tangent_point r p w d hk hc⟩

end ThreePlane.Frame
