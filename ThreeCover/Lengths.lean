module

public import ThreeCover.Recover

/-!
The center is the only point of the entire affine chart admitting a
nonzero tangent. This statement concerns ring homomorphisms on a single
ring. It is stronger than a point-by-point count in unrelated charts.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Frame

open Module LocalLength

variable {L K F ι : Type*} [Field L] [Field K] [Field F] [Algebra K L] [CharZero K]
variable {n k m : ℕ} {a : ι → Fin k → ℕ} {g : ι → Frame L (Fin n)}
variable {H : Submodule L (Fin n → L)} [Fintype ι]

open Affine

/-- Allow a common complement for the *entire* finite solution set. -/
abbrev Solution.ringAt (r : Retraction H) (g : ι → Frame L (Fin n))
    (a : ι → Fin k → ℕ) (m : ℕ) :=
  RingOf (Module.finBasis L (Dual L (Fin n → L))) (Module.finBasis L H)
    r.p (Solution.subspaces g a m) (Solution.bound k)

def Solution.pointAt (h : Solution g a m H) (r : Retraction H) :
    Solution.ringAt r g a m →ₐ[L] L :=
  origin (Module.finBasis L (Dual L (Fin n → L))) (Module.finBasis L H)
    r _ _ h.rank_bound

def Solution.chartAt (h : Solution g a m H) (r : Retraction H) :
    PlaneChart (h.pointAt r) H :=
  originChart (Module.finBasis L (Dual L (Fin n → L))) (Module.finBasis L H)
    r _ _ h.rank_bound

omit [Fintype ι] in
theorem Solution.equationsAt (h : Solution g a m H) (r : Retraction H) :
    Equations g a m (h.chartAt r) :=
  fun i j => origin_rank (Module.finBasis L (Dual L (Fin n → L)))
    (Module.finBasis L H) r _ _ h.rank_bound (i,j)

omit [Fintype ι] in
theorem Solution.tangentAt (h : Solution g a m H) (r : Retraction H)
    (c : Critical H (steps g a m)) : ∃ d, First (h.pointAt r) d ∧ d ≠ 0 := by
  obtain ⟨X, hx⟩ := c
  exact origin_tangent (Module.finBasis L (Dual L (Fin n → L))) (Module.finBasis L H)
    r _ _ X h.rank_bound (fun z => hx.vertical z.1 z.2) hx.2

omit [Fintype ι] in
theorem Solution.all_points (h : Solution g a m H) (r : Affine.Retraction H)
    (π : Solution.ringAt r g a m →ₐ[L] L) :
    ∃ P, Solution g a m P ∧ (P = H → π = (h.pointAt r)) ∧
      ∃ B : PlaneChart π P, Equations g a m B := by
  obtain ⟨P,hp,hr,he,B,hB⟩ :=
    Affine.recover (Module.finBasis L (Dual L (Fin n → L))) (Module.finBasis L H)
      r _ _ h.rank_bound π
  refine ⟨P, ⟨hp.trans h.1, ?_⟩, he, B, fun i j => hB (i,j)⟩
  intro i j
  have hb : finrank L (P.map (steps g a m i j).mkQ) ≤ k - (j.val + 1) := hr (i,j)
  have hu := residue_rank P (steps g a m i j)
  have hk := h.1
  omega

theorem Solution.unique_tangent_point (h : Solution g a m H) (r : Affine.Retraction H)
    (p : Shape a n m) (w : Positive F a n m) (d : Divisorial K g) (hk : k ≤ 3)
    (c : Critical H (steps g a m)) :
    ∀ π : Solution.ringAt r g a m →ₐ[L] L, π ≠ (h.pointAt r) →
      ∀ f, First π f → f = 0 := by
  intro π hπ f hf
  obtain ⟨P,hp,he,B,hB⟩ := h.all_points r π
  by_contra hne
  obtain ⟨T, ht⟩ := B.realizes f
  have hc := hB.critical p d hp ht hf hne
  exact hπ (he (unique_critical p w d hk h c hp ⟨T,hc⟩))

theorem Solution.center_obstructed (h : Solution g a m H) (r : Affine.Retraction H)
    (p : Shape a n m) (w : Positive F a n m) (d : Divisorial K g) (hk : k ≤ 3)
    (c : Critical H (steps g a m)) :
    ∃ f, First (h.pointAt r) f ∧ f ≠ 0 ∧ Spans (h.pointAt r) f ∧ ¬∃ u, Second (h.pointAt r) f u := by
  obtain ⟨f, ht, hn⟩ := h.tangentAt r c
  exact ⟨f, ht, hn, fun _ hu => (h.equationsAt r).scalar p d h ht hn hu,
    no_second (h.equationsAt r) p w d hk h ht hn⟩

end ThreePlane.Frame
