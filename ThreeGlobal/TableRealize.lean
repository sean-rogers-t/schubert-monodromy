module

public import ThreeGlobal.TableEquations

/-!
# Intersections of actual geometric generic solutions

Read all specified intersections from a single simultaneous assignment
of the projectors. Conversely lift any labeling to such an assignment.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Tables

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Pair ThreePlane.Cover ThreePlane.Place
open Module ThreePlane.Profile ThreePlane.Blocks

variable {K ι I J : Type} [Field K] {n k m : ℕ} {a : ι → Fin k → ℕ}

def ranksOf (p : I → Points K ι n m a) (S : Finset I) :=
  finrank (Generic K ι n) ↥(S.inf fun i => (p i).val)

variable [Fintype ι] [CharZero K] (s : Shape a n m)

include s in
theorem read_table {W : Data I J ι k n (Generic K ι n)}
    {D : I → I → ℕ} {S : J → Finset I} {r : J → ℕ}
    (h : valid W a m (ground K ι n m a) D S r) :
    ∃ p : I → Points K ι n m a, pattern p = D ∧ ∀ j, ranksOf p (S j) = r j := by
  obtain ⟨p,hp,hw⟩ := recover_named s h.1
  refine ⟨p,hp,fun j => ?_⟩
  obtain ⟨⟨ht,hr⟩,hc⟩ := h.2 j
  rw [trace_space ht,hc.exact (fun i => (h.1 i).1.1)] at hr
  rw [funext hw] at hr
  exact Nat.cast_injective (R := Generic K ι n) hr

include s in
theorem make_table (p : I → Points K ι n m a) (S : J → Finset I) :
    ∃ W, valid W a m (ground K ι n m a) (pattern p) S (fun j => ranksOf p (S j)) := by
  obtain ⟨U,hu,he⟩ := realize_named s p
  let P := fun i => U (.inl i)
  let T := fun j => projection ((S j).inf (fun i => space (P i)))
  choose X hX using fun j => cut_exists (S j) P (fun i => (hu i).1.1)
  let W : Data I J ι k n (Generic K ι n) := fun z => match z with
    | .inl u => U u
    | .inr (j,none) => T j
    | .inr (j,some i) => X j i
  refine ⟨W,hu,fun j => ⟨⟨projection_idem _,?_⟩,hX j⟩⟩
  change (T j).trace = _
  simp only [T,projection_trace,P,he,ranksOf]

end ThreePlane.Tables
