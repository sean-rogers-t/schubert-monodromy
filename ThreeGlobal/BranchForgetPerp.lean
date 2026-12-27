module

public import ThreeGlobal.BranchForgetDiagonal
public import ThreeGlobal.BranchLabelExact

/-!
# The marked differential in diagonal coordinates
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover Branch Obstruction Block

variable {K L ι : Type} [Field K] [Field L] [Algebra K L]
    {n : ℕ} {r : VectorZ ι n} {ar : ι → Arrows n L}

namespace PacketChart

variable (g : PacketChart K r) {X : g.Graphs L}

def labels (X : g.Graphs L) (ar : ι → Arrows n L) :=
  Sum.elim (values (g.restriction X ar)) (values (g.quotient X ar))

theorem homZero_of_perp (hx : preserved ar (g.packet X))
    (h : Perp (g.restriction X ar) (g.quotient X ar)) :
    HomZero ar ⊥ (g.packet X) (g.packet X) ⊤ := by
  intro Z _ _ hz
  let M := fun v => g.proj X v * (Z v * g.inc X v)
  have eq : M = 0 := (perp_iff.mp h).1 M (by
    intro b
    have t := (g.stable_graph_iff X _).mp (hz b)
    rw [deltaAt, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, g.restriction_commutes hx,
      ← Matrix.mul_assoc (Z _), Matrix.mul_assoc (matrixOf _ _),
      ← Matrix.mul_assoc (g.proj X _) (matrixOf _ _), g.quotient_commutes hx,
      Matrix.mul_assoc (g.quotient _ _ _), ← Matrix.mul_assoc (g.proj X _), sub_eq_zero] at t
    exact t)
  exact fun v => (g.stable_graph_iff X _).mpr (congrFun eq v)

theorem perp_of_homZero [Fintype ι] (hx : Balanced ar (g.packet X))
    (h : HomZero ar ⊥ (g.packet X) (g.packet X) ⊤) :
    Perp (g.restriction X ar) (g.quotient X ar) := by
  apply perp_of_no_maps
  · rw [g.rank_inside X, g.rank_outside X, hx.zero]
  intro M hm
  choose s hs using g.proj_section X
  have e (v) : g.proj X v * (s v * M v) = M v := by rw [← Matrix.mul_assoc, hs, Matrix.one_mul]
  have ht := g.annihilate X hx.keep h (fun v => s v * M v) (by
    intro b
    rw [e, e]
    exact hm b)
  exact funext fun v => (e v).symm.trans (ht v)

theorem perp_generic [Fintype ι] [CharZero K] (q : Problem K ar r) (hr : 0 ≤ r)
    (hx : preserved ar (g.packet X)) :
    Perp (g.restriction X ar) (g.quotient X ar) := by
  have b : Balanced ar (g.packet X) := ⟨hx, by rw [g.rk_graph hr, q.zero]⟩
  exact g.perp_of_homZero b (b.rigid q.free)

end PacketChart

end ThreePlane.Exchange
