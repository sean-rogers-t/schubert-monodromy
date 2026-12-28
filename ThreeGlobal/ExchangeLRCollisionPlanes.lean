module

public import ThreeGlobal.ExchangeLRCollisionData
public import ThreeGlobal.ExchangeLRRepresent

/-!
# Two alternatives at a shared vector

In the two-dimensional quotient, a nonzero shared image forces the
marked lines to agree. A zero shared image gives the forced vector
of the shorter problem. Genericity of the fused array separates these
alternatives on actual solution planes.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Chart.Collision

variable {ι : Type} {n a b : ℕ} {d : ι → ℕ} {f : Data n 0 (merged a b d)}
variable {p : Anchor n (Option (Option ι))} {u : Point n (Option (Option ι))}

def retain : Option ι → Option (Option ι)
  | none => none
  | some i => some (some i)

def fusePoint (u : Point n (Option (Option ι))) : Point n (Option ι) :=
  (u.1, u.2 ∘ retain)

def fuseAnchor (p : Anchor n (Option (Option ι))) : Anchor n (Option ι) :=
  (p.1, p.2 ∘ retain)

theorem fuse_normal (r : Normal p u) : Normal (fuseAnchor p) (fusePoint u) :=
  ⟨r.1,fun i => r.2 (retain i)⟩

theorem shorten_solved (s : Solved (special f) u) (z : col u.1 (shared f) = 0) :
    Solved (shorter f) u := by
  refine ⟨fun _ => z,?_⟩
  rintro (_|(_|i)) j
  · exact s.2 none j.succ
  · exact s.2 (some none) j.succ
  exact s.2 (some (some i)) j

theorem fuse_solved (r : Normal p u) (s : Solved (special f) u)
    (e : det (u.2 (some none)) (u.2 none) = 0) : Solved f (fusePoint u) := by
  refine ⟨fun j => Fin.elim0 j,?_⟩
  rintro (_|i)
  · apply (fused_iff f (fun z => det (u.2 none) (col u.1 z) = 0)).mpr
    refine ⟨s.2 none 0,fun j => s.2 none j.succ,fun j => ?_⟩
    exact det_trans (r.mark _) e (s.2 (some none) j.succ)
  exact s.2 (some (some i))

theorem agree (s : Solved (special f) u) (z : col u.1 (shared f) ≠ 0) :
    det (u.2 (some none)) (u.2 none) = 0 := by
  apply det_trans z
  · rw [swap_det,show det (u.2 (some none)) (col u.1 (shared f)) = 0 from s.2 (some none) 0,
      neg_zero]
  rw [swap_det,show det (u.2 none) (col u.1 (shared f)) = 0 from s.2 none 0,neg_zero]

variable {H : Submodule ℂ (V n)}

private theorem from_fused (h : H ∈ Planes f) : H ∈ Planes (special f) := by
  obtain ⟨L,le,proper,cut⟩ := h.2.2 none
  obtain ⟨head,left,right⟩ := (fused_iff f (fun z => z ∈ L)).mp cut
  refine ⟨h.1,fun j => Fin.elim0 j,?_⟩
  rintro (_|(_|i))
  · refine ⟨L,le,proper,fun j => ?_⟩
    change Fin (a+1+1) at j
    cases j using Fin.cases with
    | zero => exact head
    | succ j => exact left j
  · refine ⟨L,le,proper,fun j => ?_⟩
    change Fin (b+1+1) at j
    cases j using Fin.cases with
    | zero => exact head
    | succ j => exact right j
  exact h.2.2 (some i)

private theorem from_shorter (h : H ∈ Planes (shorter f)) : H ∈ Planes (special f) := by
  have head : shared f ∈ H := h.2.1 0
  refine ⟨h.1,fun j => Fin.elim0 j,?_⟩
  rintro (_|(_|i))
  · obtain ⟨L,le,proper,cut⟩ := h.2.2 none
    refine ⟨L,le,proper,fun j => ?_⟩
    change Fin (a+1+1) at j
    cases j using Fin.cases with
    | zero => exact le head
    | succ j => exact cut j
  · obtain ⟨L,le,proper,cut⟩ := h.2.2 (some none)
    refine ⟨L,le,proper,fun j => ?_⟩
    change Fin (b+1+1) at j
    cases j using Fin.cases with
    | zero => exact le head
    | succ j => exact cut j
  exact h.2.2 (some (some i))

variable [Fintype ι]

theorem planes (f : Data n 0 (merged a b d)) :
    Planes (special f) = Planes f ∪ Planes (shorter f) := by
  refine Set.Subset.antisymm ?_ (Set.union_subset (fun _ => from_fused) (fun _ => from_shorter))
  intro H h
  obtain ⟨p,u,r,s,rfl⟩ := represent h
  by_cases z : col u.1 (shared f) = 0
  · exact .inr (r.mem (shorten_solved s z))
  exact .inl ((fuse_normal r).mem (fuse_solved r s (agree s z)))

theorem disjoint (h : Free f) (sq : Square n 0 (merged a b d)) :
    Disjoint (Planes f) (Planes (shorter f)) := by
  apply Set.disjoint_left.mpr
  intro H hf hs
  obtain ⟨p,u,r,s,rfl⟩ := represent hf
  exact h.nonzero sq r s none 0 (mem_ker.mp (hs.2.1 0))

end ThreePlane.Compute.LR.Chart.Collision
