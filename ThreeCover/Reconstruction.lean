module

public import ThreeCover.MinorTest

/-!
# Recovery of a ramified plane using only the target

The rank-free condition is codimension at most one for the common image
inside the plane. For k ≤ 3 this needs no extra check. Given a reduced
equation of the framed branch, the reconstruction itself only uses the
frame, its partial derivatives and linear subspace operations.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Frame

open Cover Module MvPolynomial LocalLength

variable {K L F ι : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]
  [Field F] [Fintype ι] {n m k : ℕ}
  {a : ι → Fin k → ℕ} {g : ι → Frame L (Fin n)} {H : Submodule L (Fin n → L)}
  {ω : Dual L (ι → End L (Fin n → L))} {A : ι → End L (Fin n → L)}

def recoverPlane (g : ι → Frame L (Fin n)) (a : ι → Fin k → ℕ) (m : ℕ)
    (E : Submodule L (Fin n → L)) :=
  if finrank L E = k then E else
    fixedHull E (fun t : ι × Fin k => steps g a m t.1 t.2) (fun t => t.2.val + 1)

/-- A transverse reference and a divisorial solution suffice for recovery
from ANY subspace of codimension at most one in that solution. -/
theorem recovery (p : Shape a n m) (w : Positive F a n m) (d : Divisorial K g)
    (h : Solution g a m H) {E : Submodule L (Fin n → L)}
    (he : E ≤ H) (hr : k ≤ finrank L E + 1) : recoverPlane g a m E = H := by
  unfold recoverPlane
  split
  next hEq => exact Submodule.eq_of_le_of_finrank_le he (h.1.trans hEq.symm).le
  next hne =>
    have := Algebra.charZero_of_charZero K L
    have : Infinite L := Infinite.of_injective (fun n : ℕ => (n : L)) Nat.cast_injective
    have ht : H ∈ through g a m E := in_through.mpr ⟨he,h⟩
    have hl := (Submodule.finrank_mono he).trans h.1.le
    refine (fixed_eq_hull ht (by omega) ((Set.finite_singleton H).subset ?_)).symm
    intro Q hQ
    obtain ⟨heQ,hq⟩ := in_through.mp hQ
    exact Set.mem_singleton_iff.mpr (through_unique p w d h hq he heQ hr)

/-- The all-rank criterion combines the two independent bounds on
vertical rank and conormal image dimension. -/
theorem large_image_fiber (p : Shape a n m) (w : Positive F a n m) (d : Divisorial K g)
    (h : Solution g a m H) (c : Critical H (steps g a m))
    (hn : Normal H (steps g a m) ω) (rep : Represents ω A)
    (hr : k ≤ finrank L (shared A) + 1) :
    recoverPlane g a m (shared A) = H ∧ (solutions g a m).Finite ∧
    Nonempty (h.fiberRing ≃ₐ[L] DualNumber L) ∧
    ∀ P, ∀ hp : Solution g a m P, P ≠ H →
      ¬Critical P (steps g a m) ∧ Nonempty (hp.fiberRing ≃ₐ[L] L) := by
  have he := rep.shared_le hn
  have unique (P) (hp : Solution g a m P) (cp : Critical P (steps g a m)) : P = H :=
    through_unique p w d h hp he (rep.shared_le (common_normal p d h hn hp cp)) hr
  refine ⟨recovery p w d h he hr, ?_, ?_, ?_⟩
  · refine ((regular_finite p d).insert H).subset fun Q hQ => ?_
    by_cases hC : Critical Q (steps g a m)
    · exact Or.inl (unique Q hQ hC)
    exact Or.inr ⟨hQ,hC⟩
  · obtain ⟨f,ht,hf⟩ := h.critical_tangent c
    refine ⟨localizedDualNumber _ (augIdeal_fg h.point) ht hf
      (fun _ hu => h.equations.scalar p d h ht hf hu) ?_⟩
    rintro ⟨u,hu⟩
    obtain ⟨T,hT⟩ := h.chart.realizes f
    obtain ⟨Z,hZ⟩ := h.chart.realizes u
    have hv := h.equations.critical p d h hT ht hf
    have hz (i j) : SecondLift H (steps g a m i j) T Z := by
      have hl : h.chart.RankLE (steps g a m i j) (finrank L H - (j.val + 1)) := by
        rw [congrArg (fun z : ℕ => z - (j.val + 1)) h.1]
        exact h.equations i j
      exact hl.second (exact_ranks p d h i j) hT hZ ht hu
    obtain ⟨h₁,_,h₂⟩ := contact_bound p w d h hv hn rep hz
    omega
  · intro Q hQ hne
    have hs : ¬Critical Q (steps g a m) := fun cq => hne (unique Q hQ cq)
    exact ⟨hs, hQ.simple p d hs⟩

/-- For two- and three-planes the target data and a reduced equation
recover the ramified plane. H never appears as input to recoverPlane. -/
theorem equation_recovery [Algebra K F] {g₀ : ι → Frame F (Fin n)}
    {P : MvPolynomial (ι × Fin n × Fin n) K} (p : Shape a n m)
    (hi : AlgebraicIndependent K (flagEntries g₀))
    (h₀ : ∃ H, Solution g₀ a m H)
    (hgen : entryIdeal K (flagEntries g) = Ideal.span {P}) (hne : P ≠ 0)
    (hk : k ≤ 3) (h : Solution g a m H) (c : Critical H (steps g a m)) :
    recoverPlane g a m (shared (entryTuple g (partials g P))) = H := by
  obtain ⟨_,_,_,hr,hall⟩ := equation_conormal p hi h₀ hgen hne h c
  exact recovery p (positive_of_independent hi h₀) (divisorial_of_ker_eq_span_singleton hgen)
    h (hall H h c).2.1 (by omega)

end ThreePlane.Frame
