module

public import Schubert.Divisor
public import Schubert.Recovery

@[expose] public section

/-!
# Uniqueness at a common tangent image

The first theorem is elementary cancellation in the moving frame coordinates.
The second applies the height-one theorem at the actual generic chart point.
It remains a geometric task to show that two ramified lifts over a general
branch value have the same tangent image after passing to common coordinates.
-/

namespace Schubert.FrameMap
open Matrix

theorem same_of_graph {K α β ι : Type*} [Field K] [Fintype α] {d : ι → ℕ}
    (w z : Source K α β d) (same : forget w = forget z) (hx : w.1.1 = z.1.1)
    (inj : ∀ i, Function.Injective (z.2.2.2 i).mulVec) : w = z := by
  have hg : w.2.2.1 = z.2.2.1 := congrArg (fun f => f.2.2.1) same
  have hb : w.2.2.2 = z.2.2.2 := by
    funext i
    have h := congrArg (fun f => f.2.2.2 i) same
    simp only [forget, hx, hg] at h
    exact add_left_cancel h
  have hw : w0 w = w0 z := congrArg (fun f => f.2.1) same
  have hl : w.1.2 = z.1.2 := by
    funext i
    have h := congrArg (fun f => f.1 i) same
    simp only [forget,hx,hb,hw] at h
    exact inj i (add_left_cancel h)
  have hv : w.2.1 = z.2.1 := by
    funext i
    have h := congrFun hw i
    simp only [w0,hl,hg] at h
    exact add_right_cancel h
  exact Prod.ext (Prod.ext hx hl) (Prod.ext hv (Prod.ext hg hb))

end Schubert.FrameMap

namespace Schubert.Chart
open Matrix FrameMap Framed Augmented Derivative Slice

variable {k ι α β : Type*} [Field k] [Infinite k]
  [Fintype ι] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [DecidableEq ι]
  {a : ι → ℕ} (p : ι → α) (q : ∀ i, Fin (Fintype.card β - a i) → β)

/-- There is no second framed lift of these inputs with differential
image contained in that of the chosen generic ramified lift. -/
theorem unique_lift (e : (ι × β) ≃ Out α β ι a)
    (inj : ∀ i, Function.Injective (q i))
    (pos : ∀ i, 0 < a i) (sizes : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (P : Ideal (MvPolynomial (Variables p q) k)) [P.IsPrime]
    (height : P.height = 1) (contains : J p q k e ∈ P)
    (finite : Finite (Solutions (Fintype.card α) (data p q (genericCoords P)))) :
    let F := FractionRing (MvPolynomial (Variables p q) k ⧸ P)
    ∀ (l : ∀ i, Fin (Fintype.card β - a i) → F)
      (w : Source F α β (fun i => Fintype.card β - a i)),
      let z := source p q (genericCoords P) l
      forget w = forget z →
      LinearMap.range (differential w) ≤ LinearMap.range (differential z) → w = z := by
  intro F l w z same image
  let c := genericCoords P
  let v := decodeMarks p q c
  let N := decodeRows p q c
  have norm := decode_norm p q c inj
  obtain ⟨_,_,_,_,spans,u,_,live,rel,coeff⟩ :=
    ramification_divisor p q e inj pos sizes total P height contains finite
  have left := (left_iff e v N u).mpr ⟨rel,coeff⟩
  rw [← raw_field] at left
  have graphEq := unique_graph e w z same image spans
    (fun j => u j.1 j.2) live left
  apply same_of_graph w z same graphEq
  intro i
  have hi := ChartInputs.T_injective norm i
  rw [FrameInputs.T_eq N (FrameInputs.rows N) (fun _ _ _ => rfl) i] at hi
  exact hi

end Schubert.Chart
