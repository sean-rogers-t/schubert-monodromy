module

public import Schubert.HeightOneColumns
public import Schubert.GraphFamily

@[expose] public section

/-! # Marked graph coordinates over arbitrary test rings

The three coordinates specifying a graph frame are the solution graph,
the input columns and the normalized marked combinations. We record the
entire marked point, without dropping its lines.
-/

noncomputable section
namespace Schubert.Divisorial
open Module Global Descent FrameMap FrameInputs Intrinsic GrassIncidence Reindex

universe u
variable {α β ι R S K : Type u} [CommRing R] [CommRing S] [Field K]
    [Fintype α] [Fintype β] {a : ι → ℕ}

def displayedMark (w : SFrame R α β a) (i : ι) :=
  frameLin (forget w) i (1,-w.1.2 i)

structure Displays (D : Data R α β a) (w : SFrame R α β a) : Prop where
  graph : D.2.1 = H w.1.1
  planes : ∀ i, (D.1 i).toSubmodule = LinearMap.range (frameLin (forget w) i)
  lines : ∀ i, (D.2.2 i).val.toSubmodule = Submodule.span R {displayedMark w i}

theorem displayedMark_map (φ : R →+* S) (w : SFrame R α β a) (i : ι) :
    mapAmbient φ (displayedMark w i) = displayedMark (sourceMap φ w) i := by
  rw [displayedMark,displayedMark,forget_sourceMap,← frameLin_mapCoeffs]
  have e : mapCoeffs φ (1,-w.1.2 i) = (1,-(sourceMap φ w).1.2 i) :=
    Prod.ext (map_one φ) (funext fun _ => map_neg φ _)
  rw [e]

variable {T : Data K α β a} {z : SFrame K α β a} {w : SFrame R α β a} {D : Data R α β a}

theorem Displays.unique {D' : Data R α β a} (h : Displays D w) (h' : Displays D' w) :
    D = D' :=
  total_ext (funext fun i => Grassmannian.ext ((h.planes i).trans (h'.planes i).symm))
    (h.graph.trans h'.graph.symm)
    (fun i => Grassmannian.ext ((h.lines i).trans (h'.lines i).symm))

theorem Displays.map (h : Displays D w) (φ : R →+* S) :
    Displays (mapTotal φ D) (sourceMap φ w) := by
  constructor
  · change mapPlane φ D.2.1 = _
    rw [h.graph]
    exact Grassmannian.ext (extends_H φ w.1.1)
  · intro i
    rw [forget_sourceMap]
    exact frame_lift_range φ D.1 _ h.planes i
  · intro i
    have e := Parametric.map_span φ (D.2.2 i).val (fun _ : Unit => displayedMark w i)
      (by rw [Set.range_const]; exact h.lines i)
    rw [Function.comp_def,Set.range_const,displayedMark_map] at e
    exact e

theorem displayedMark_ne_zero (inj : ∀ i, Function.Injective (frame (forget z) i)) (i : ι) :
    displayedMark z i ≠ 0 := mark_nonzero _ inj i _

/-- Independent special frames suffice to construct a whole family,
including the displayed marks, before passing to any field. -/
theorem displays_of_special (ρ : R →+* K) (hu : ∀ r, ρ r ≠ 0 → IsUnit r)
    (w : SFrame R α β a)
    (hi : ∀ i, Function.Injective (frame (forget (sourceMap ρ w)) i)) :
    ∃ D : Data R α β a, Displays D w := by
  obtain ⟨B,hB⟩ := frame_planes ρ hu (forget w) (by rwa [← forget_sourceMap])
  have ex (i : ι) : ∃ L : Line R α β, L.toSubmodule =
      Submodule.span R {displayedMark w i} := by
    obtain ⟨L,hL⟩ := Parametric.columns_plane ρ hu (fun _ : Unit => displayedMark w i)
      (n := Fintype.card α + Fintype.card β - 1)
      (by rw [Function.comp_def,Set.range_const,Fintype.card_unit,displayedMark_map]
          exact finrank_span_singleton (displayedMark_ne_zero hi i))
      (by rw [Fintype.card_unit])
    rw [Set.range_const] at hL
    exact ⟨L,hL⟩
  choose L hL using ex
  have le (i : ι) : (L i).toSubmodule ≤ (H w.1.1).toSubmodule ⊓ (B i).toSubmodule := by
    rw [hL,hB,Submodule.span_singleton_le_iff_mem]
    exact ⟨(mem_H _ _).mpr (incident_forget w i),⟨_,rfl⟩⟩
  exact ⟨⟨B,H w.1.1,fun i => ⟨L i,le i⟩⟩,rfl,hB,hL⟩

/-- On the field locus of line intersections the given marked point and
the frame agree on all three kinds of data. -/
theorem AtFrame.displays (h : AtFrame T z) (dim : 0 < Fintype.card α + Fintype.card β)
    (lines : Model.LinePoint z) : Displays T z := by
  have sol : T.2.1 = H z.1.1 := Grassmannian.ext (h.solution.trans (Witness.H_eq_graph z).symm)
  have inp (i : ι) : (T.1 i).toSubmodule = LinearMap.range (frameLin (forget z) i) :=
    congrArg (fun B => (B i).toSubmodule) h.inputs.symm
  refine ⟨sol,inp,fun i => ?_⟩
  have eq : (T.2.2 i).val.toSubmodule =
      (H z.1.1).toSubmodule ⊓ LinearMap.range (frameLin (forget z) i) := by
    apply Submodule.eq_of_le_of_finrank_le _ ((lines i).trans (line_dim dim _).symm).le
    rw [← sol,← inp]
    exact (T.2.2 i).property
  apply eq_span_singleton_of_mem_of_finrank_eq_one (line_dim dim _) _ (displayedMark_ne_zero h.full i)
  rw [eq]
  exact ⟨(mem_H _ _).mpr (incident_forget z i),⟨_,rfl⟩⟩

end Schubert.Divisorial
