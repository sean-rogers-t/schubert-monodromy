module

public import Schubert.BCellBasic
public import Mathlib.Topology.CWComplex.Classical.Finite

@[expose] public section

/-! # Coordinates for passing to Mathlib's classical CW complexes

The interval and square have the maximum metric, so the coordinate
changes to functions on finite sets are isometries. In particular they
identify open cubes, closed cubes and attaching spheres exactly.
-/

noncomputable section
namespace Schubert.BCell.CW
open Metric Set Topology
variable {X V E F : Type} [TopologicalSpace X]

def Index (V E F : Type) : ℕ → Type
  | 0 => V
  | 1 => E
  | 2 => F
  | _ + 3 => Empty

theorem high (V E F : Type) : ∀ n, 2 < n → IsEmpty (Index V E F n)
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | _ + 3, _ => inferInstanceAs (IsEmpty Empty)

theorem finite (V E F : Type) [Finite V] [Finite E] [Finite F] :
    ∀ n, Finite (Index V E F n)
  | 0 => inferInstanceAs (Finite V)
  | 1 => inferInstanceAs (Finite E)
  | 2 => inferInstanceAs (Finite F)
  | _ + 3 => inferInstanceAs (Finite Empty)

def one : (Fin 1 → ℝ) ≃ᵢ ℝ := IsometryEquiv.funUnique _ _
def two : (Fin 2 → ℝ) ≃ᵢ ℝ × ℝ := IsometryEquiv.piFinTwo (fun _ => ℝ)

theorem one_zero : one 0 = 0 := rfl
theorem two_zero : two 0 = 0 := rfl

section
variable {A B : Type} [MetricSpace A] [MetricSpace B] [Zero A] [Zero B] (e : A ≃ᵢ B)
    (he : e 0 = 0) {f : B → X}

include he in
theorem cont_iso (hf : ContinuousOn f (closedBall 0 1)) :
    ContinuousOn (f ∘ e) (closedBall 0 1) := by
  apply hf.comp e.continuous.continuousOn
  rw [mapsTo_iff_image_subset,e.image_closedBall,he]

include he in
theorem emb_iso (hf : IsEmbedding ((ball 0 1).domRestrict f)) :
    IsEmbedding ((ball 0 1).domRestrict (f ∘ e)) := by
  have h : MapsTo e (ball 0 1) (ball 0 1) := by
    rw [mapsTo_iff_image_subset,e.image_ball,he]
  exact hf.comp ((e.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict
    (ball 0 1) (fun x => h x.property))

end

variable (C : Cells X V E F)

def chart : (n : ℕ) → Index V E F n → (Fin n → ℝ) → X
  | 0, j => fun _ => C.vertex j
  | 1, j => C.edge j ∘ one
  | 2, j => C.face j ∘ two
  | _ + 3, j => Empty.elim j

theorem continuous_chart : ∀ n j, ContinuousOn (chart C n j) (closedBall 0 1)
  | 0, _ => continuousOn_const
  | 1, j => cont_iso one one_zero (C.edge_cont j)
  | 2, j => cont_iso two two_zero (C.face_cont j)
  | _ + 3, j => Empty.elim j

theorem embedding_chart : ∀ n j, IsEmbedding ((ball 0 1).domRestrict (chart C n j))
  | 0, _ => IsEmbedding.of_subsingleton _
  | 1, j => emb_iso one one_zero (C.edge_emb j)
  | 2, j => emb_iso two two_zero (C.face_emb j)
  | _ + 3, j => Empty.elim j

/-- The interior embedding supplies the inverse function on its image.
The forward function on the boundary remains the actual attaching map. -/
def partialChart (n : ℕ) (j : Index V E F n) : PartialEquiv (Fin n → ℝ) X :=
  InjOn.toPartialEquiv (chart C n j) (ball 0 1)
    (injOn_iff_injective.mpr (embedding_chart C n j).injective)

theorem source_eq (n : ℕ) (j : Index V E F n) :
    (partialChart C n j).source = ball 0 1 := rfl

theorem continuous_symm (n : ℕ) (j : Index V E F n) :
    ContinuousOn (partialChart C n j).symm (partialChart C n j).target := by
  let g := partialChart C n j
  let h : ↥g.target → ↥(ball (0 : Fin n → ℝ) 1) := fun y =>
    ⟨g.symm y,g.map_target y.property⟩
  have he : (ball 0 1).domRestrict (chart C n j) ∘ h = Subtype.val :=
    funext fun y => g.right_inv y.property
  have hc : Continuous h := (embedding_chart C n j).continuous_iff.mpr
    (he.symm ▸ continuous_subtypeVal)
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtypeVal.comp hc)

theorem open_zero (v : V) : chart C 0 v '' ball 0 1 = {C.vertex v} := by
  ext x
  exact ⟨fun ⟨_,_,h⟩ => h.symm, fun h => ⟨0,mem_ball_self one_pos,Eq.symm h⟩⟩

theorem open_one (j : E) : chart C 1 j '' ball 0 1 = C.edge j '' ball 0 1 := by
  change (C.edge j ∘ one) '' ball 0 1 = _
  rw [image_comp,one.image_ball,one_zero]

theorem open_two (j : F) : chart C 2 j '' ball 0 1 = C.face j '' ball 0 1 := by
  change (C.face j ∘ two) '' ball 0 1 = _
  rw [image_comp,two.image_ball,two_zero]

theorem closed_zero (v : V) : chart C 0 v '' closedBall 0 1 = {C.vertex v} := by
  ext x
  exact ⟨fun ⟨_,_,h⟩ => h.symm, fun h => ⟨0,mem_closedBall_self zero_le_one,Eq.symm h⟩⟩

theorem closed_one (j : E) :
    chart C 1 j '' closedBall 0 1 = C.edge j '' closedBall 0 1 := by
  change (C.edge j ∘ one) '' closedBall 0 1 = _
  rw [image_comp,one.image_closedBall,one_zero]

theorem closed_two (j : F) :
    chart C 2 j '' closedBall 0 1 = C.face j '' closedBall 0 1 := by
  change (C.face j ∘ two) '' closedBall 0 1 = _
  rw [image_comp,two.image_closedBall,two_zero]

end Schubert.BCell.CW
