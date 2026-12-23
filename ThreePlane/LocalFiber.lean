module

public import ThreePlane.AffinePoint
public import ThreePlane.Fiber
public import ThreePlane.LocalTruncate

/-!
Localizations of the actual affine polynomial chart at the given
solution. The noncritical point has local ring L. A critical point has
local ring L[ε]/(ε²) under the uniqueness and obstruction hypotheses.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Frame

open Module Affine LocalLength

variable {L K F ι : Type*} [Field L] [Field K] [Field F] [Algebra K L] [CharZero K]
variable {n k m : ℕ} {a : ι → Fin k → ℕ} {g : ι → Frame L (Fin n)}
variable {H : Submodule L (Fin n → L)}

namespace Solution

def bound (k : ℕ) (z : ι × Fin k) : ℕ := k - (z.2.val + 1)

def subspaces (g : ι → Frame L (Fin n)) (a : ι → Fin k → ℕ) (m : ℕ)
    (z : ι × Fin k) := steps g a m z.1 z.2

lemma rank_bound (h : Solution g a m H) (z : ι × Fin k) :
    finrank L (H.map (subspaces g a m z).mkQ) ≤ bound k z := by
  have ht := residue_rank H (steps g a m z.1 z.2)
  have hh := h.1
  have hi := h.2 z.1 z.2
  unfold subspaces bound
  omega

abbrev chartAlgebra (H : Submodule L (Fin n → L)) (g : ι → Frame L (Fin n))
    (a : ι → Fin k → ℕ) (m : ℕ) :=
  RingOf (Module.finBasis L (Dual L (Fin n → L))) (Module.finBasis L H)
    (retract H).p (subspaces g a m) (bound k)

def point (h : Solution g a m H) : chartAlgebra H g a m →ₐ[L] L :=
  origin (Module.finBasis L (Dual L (Fin n → L))) (Module.finBasis L H)
    (retract H) _ _ h.rank_bound

def chart (h : Solution g a m H) : PlaneChart h.point H :=
  originChart (Module.finBasis L (Dual L (Fin n → L))) (Module.finBasis L H)
    (retract H) _ _ h.rank_bound

theorem equations (h : Solution g a m H) : Equations g a m h.chart :=
  fun i j => origin_rank (Module.finBasis L (Dual L (Fin n → L)))
    (Module.finBasis L H) (retract H) _ _ h.rank_bound (i,j)

/-- The local ring of the affine rank-minor equations at the plane H. -/
abbrev fiberRing (h : Solution g a m H) := Localization.AtPrime (augIdeal h.point)

theorem critical_tangent (h : Solution g a m H) (c : Critical H (steps g a m)) :
    ∃ d, First h.point d ∧ d ≠ 0 := by
  obtain ⟨X, hx⟩ := c
  exact origin_tangent (Module.finBasis L (Dual L (Fin n → L))) (Module.finBasis L H)
    (retract H) _ _ X h.rank_bound (fun z => hx.vertical z.1 z.2) hx.2

variable [Fintype ι]

theorem simple (h : Solution g a m H) (p : Shape a n m) (d : Divisorial K g)
    (hc : ¬ Critical H (steps g a m)) : Nonempty (h.fiberRing ≃ₐ[L] L) := by
  refine ⟨localizedBase _ (augIdeal_fg h.point) ?_⟩
  intro f hf
  by_contra hn
  obtain ⟨X, hx⟩ := h.chart.realizes f
  exact hc ⟨X, h.equations.critical p d h hx hf hn⟩

theorem double (h : Solution g a m H) (p : Shape a n m) (w : Positive F a n m)
    (d : Divisorial K g) (hf : (solutions g a m).Finite) (hk : k ≤ 3)
    (hc : Critical H (steps g a m)) : Nonempty (h.fiberRing ≃ₐ[L] DualNumber L) := by
  obtain ⟨f, ht, hn⟩ := h.critical_tangent hc
  exact ⟨localizedDualNumber _ (augIdeal_fg h.point) ht hn
    (fun _ hu => h.equations.scalar p d h ht hn hu)
    (h.equations.no_extension p w d hf hk h ht hn)⟩

end Solution
end ThreePlane.Frame
