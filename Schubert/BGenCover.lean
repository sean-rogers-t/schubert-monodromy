module

public import Schubert.BGenCube
public import Schubert.BCellHemispheres
public import Schubert.BValMatchings
public import Schubert.BValStraighten
public import Schubert.BValProjection

@[expose] public section

/-! # The topological data of a simple cover over a sphere -/

noncomputable section
namespace Schubert.BGen
open Set Metric Topology BCell BVal OneInput PenFlag
open scoped Classical OnePoint

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p : Y → X} {D : Set X} {d : ℕ}

/-- All cardinalities are of set-theoretic fibers. A deficient fiber loses
one point. The ordinary sheets form a connected covering. -/
structure SphereCover (p : Y → X) (D : Set X) (d : ℕ) : Prop where
  base : ∃ e₀ : OnePoint ℂ ≃ₜ X, e₀ ∞ ∉ D
  finite : D.Finite
  cont : Continuous p
  fin : ∀ x, (p ⁻¹' {x}).Finite
  op : IsOpenMap p
  cov : IsCoveringMapOn p Dᶜ
  size : ∀ x ∉ D, Nat.card (p ⁻¹' {x}) = d
  loss : ∀ x ∈ D, Nat.card (p ⁻¹' {x}) + 1 = d
  conn : IsPreconnected (p ⁻¹' Dᶜ)

theorem sphere_cover {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    {i : ι} {P : Flag ℂ α β a i} (H : PencilTheorem P d) :
    SphereCover (projection P) (branchValues P) d := by
  refine ⟨ordinary_infinity H,H.finite,continuous_projection P,
    fun x => Set.finite_coe_iff.mp (H.fiber_size x).1,projection_open H,
    by rw [branchValues,compl_compl]; exact H.covering,?_,?_,ordinary_connected H⟩
  · intro x hx
    simpa only [ite_eq_right hx,add_zero] using (H.fiber_size x).2
  intro x hx
  simpa only [ite_eq_left hx] using (H.fiber_size x).2

namespace SphereCover

variable [T2Space X] [T2Space Y] [CompactSpace Y] (H : SphereCover p D d)
include H

omit [T2Space Y] [CompactSpace Y] in
theorem cells :
    ∃ (T : Finset ℝ) (C : Cells X (Option ↥T) (Option ↥T) Bool),
      D ⊆ range C.vertex ∧ Hemispheres D T C.face := by
  obtain ⟨e₀,h₀⟩ := H.base
  obtain ⟨e,he,real⟩ := straighten D H.finite e₀
  exact hemisphere D H.finite e (by rwa [he]) real

theorem labels {T : Finset ℝ} (C : Cells X (Option ↥T) (Option ↥T) Bool)
    (sub : D ⊆ range C.vertex) :
    ∃ A : Bool → Fin d → ℝ × ℝ → Y, Labels p D C.face A := by
  have good (b) (x) (hx : x ∈ ball 0 1) : C.face b x ∉ D := by
    intro bad
    obtain ⟨v,hv⟩ := sub bad
    exact C.face_ne_vertex b x hx v hv.symm
  choose A ca over inj all using fun b =>
    cube_lifts H.cont H.fin H.op H.cov H.size (C.face_cont b) (good b)
  exact ⟨A,ca,over,inj,all⟩

/-- The connectedness inequality is independent of the divisor computation. -/
theorem lower : 2*d ≤ D.ncard + 2 := by
  obtain ⟨T,C,sub,B⟩ := H.cells
  obtain ⟨A,L⟩ := H.labels C sub
  exact lower_bound B L H.conn H.loss

end SphereCover
end Schubert.BGen
