module

public import ThreeGlobal.TilePositive
public import ThreeGlobal.DisjointSquare

/-!
# A positive Schubert problem with no common cutting space

On Gr(5,10) take three rows of length four, columns of heights four
and three, two rows of length two and two single boxes. A packing
proves nonemptiness, and the staircase theorem supplies disjoint
generic solutions. Consequently no five-space meets them all in
dimension at least three.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Cover ThreePlane.Pair
open Module Tile ThreePlane.Place

/-- A fixed space meeting every solution in dimension at least r
must have dimension at least twice r under the staircase condition. -/
theorem cutting_bound {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    {n k r : ℕ} {a : ι → Fin k → ℕ} (s : Shape a n k)
    (p : ∃ P, Solution (geometricCell K ι n) a k P)
    (stair : ∀ i j, a i j + (j.val + 1) ≤ k)
    (V : Submodule (Generic K ι n) (Fin n → Generic K ι n))
    (h : ∀ P : ↥(solutions (geometricCell K ι n) a k),
      r ≤ finrank (Generic K ι n) ↥(V ⊓ P.val)) :
    r + r ≤ finrank (Generic K ι n) V := by
  obtain ⟨P,Q,hd⟩ := (disjoint_iff_staircase s p).mpr stair
  have he := Submodule.finrank_sup_add_finrank_inf_eq (V ⊓ P.val) (V ⊓ Q.val)
  have hd' : Disjoint (V ⊓ P.val) (V ⊓ Q.val) := hd.mono inf_le_right inf_le_right
  rw [hd'.eq_bot, finrank_bot, add_zero] at he
  exact ((Nat.add_le_add (h P) (h Q)).trans he.ge).trans
    (Submodule.finrank_mono (sup_le inf_le_left inf_le_left))

namespace Gr510

private def order : Fin 9 → Fin 10 → Fin 10 :=
  ![![5,0,6,7,8,9,1,2,3,4],
    ![5,1,6,7,8,9,0,2,3,4],
    ![6,2,5,7,8,9,0,1,3,4],
    ![6,7,8,9,0,1,3,4,5,2],
    ![5,7,8,9,2,3,4,6,0,1],
    ![5,6,7,3,8,9,0,1,2,4],
    ![5,6,7,4,8,9,0,1,2,3],
    ![5,6,8,9,3,7,0,1,2,4],
    ![5,6,8,9,4,7,0,1,2,3]]

private def reverseOrder : Fin 9 → Fin 10 → Fin 10 :=
  ![![1,6,7,8,9,0,2,3,4,5],
    ![6,1,7,8,9,0,2,3,4,5],
    ![6,7,1,8,9,2,0,3,4,5],
    ![4,5,9,6,7,8,0,1,2,3],
    ![8,9,4,5,6,0,7,1,2,3],
    ![6,7,8,3,9,0,1,2,4,5],
    ![6,7,8,9,3,0,1,2,4,5],
    ![6,7,8,4,9,0,1,5,2,3],
    ![6,7,8,9,4,0,1,5,2,3]]

private def owner : Fin 10 → Fin 10 → Fin 9 :=
  ![![0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0],
    ![3,3,2,3,3,0,0,0,0,0],
    ![0,1,4,4,4,0,0,0,0,0],
    ![0,1,2,7,8,0,0,0,0,0],
    ![0,1,2,5,6,0,0,0,0,0],
    ![0,1,2,5,6,0,0,0,0,0]]

set_option maxRecDepth 4096 in
private theorem permutations : ∀ i j, reverseOrder i (order i j) = j ∧
    order i (reverseOrder i j) = j := by decide

private def axes (i : Fin 9) : Equiv.Perm (Fin 10) :=
  ⟨order i,reverseOrder i,fun j => (permutations i j).1,fun j => (permutations i j).2⟩

private theorem pivots : Pivots shape axes := by
  unfold Pivots
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem packing : Packing 5 axes owner := by
  unfold Packing
  decide

variable (K : Type) [Field K] [CharZero K]

theorem positive : ∃ P, Solution (geometricCell K (Fin 9) 10) partitions 5 P :=
  nonempty_of_packing K shape pivots packing

theorem disjoint_pair :
    ∃ P Q : ↥(solutions (geometricCell K (Fin 9) 10) partitions 5), Disjoint P.val Q.val :=
  (disjoint_iff_staircase shape (positive K)).mpr staircase

/-- Even after extending to the algebraic closure of the generic flag
field there is no common cutting five-space. -/
theorem no_cut :
    ¬ ∃ V : Submodule (Generic K (Fin 9) 10) (Fin 10 → Generic K (Fin 9) 10),
       finrank (Generic K (Fin 9) 10) V = 5 ∧
       ∀ P : ↥(solutions (geometricCell K (Fin 9) 10) partitions 5),
         3 ≤ finrank (Generic K (Fin 9) 10) ↥(V ⊓ P.val) := by
  rintro ⟨V,he,h⟩
  have ht := cutting_bound shape (positive K) staircase V h
  omega

end Gr510

end ThreePlane.Profile
