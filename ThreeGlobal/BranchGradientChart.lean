module

public import ThreeGlobal.BranchGradientLinear

/-!
# The obstruction formula for the derivative of the rank divisor

An arrow variation representing the infinitesimal failure to intertwine
the perturbed diagonal blocks must lie in the critical hyperplane.
The fold obstruction shows this is a nonzero linear constraint.
Thus the test is exact for tangent directions to the diagonal divisor.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch Obstruction Block

variable {K E ι : Type} [Field K] [Field E] [Algebra K E]
    {n : ℕ} {r : VectorZ ι n} {ar : ι → Arrows n E}


namespace PacketChart
open Branch.Incidence

variable (g : PacketChart K r) {P : g.Graphs E}
    {M : VertexMaps g.inside g.outside E}

theorem liftable_iff_attained (hp : preserved ar (g.packet P))
    {Y : Block.Family g.inside E} {T : Block.Family g.outside E} {N : Motions ι n E}
    (e : ∀ b, g.proj P (armTarget b) * (N b * g.inc P (armSource b)) =
      M (armTarget b) * Y b - T b * M (armSource b)) :
    Sum.elim (values Y) (values T) ∈ liftable (g.restriction P ar) (g.quotient P ar) M ↔
      N ∈ attained ar (g.packet P) := by
  have step (X : Changes ι n E) (b : ArmArrow ι n) :
      N b - deltaAt ar X b ∈ stable (g.packet P (armSource b)) (g.packet P (armTarget b)) ↔
        M (armTarget b) * Y b - T b * M (armSource b) =
        g.proj P (armTarget b) * (X (armTarget b) * g.inc P (armTarget b)) *
          g.restriction P ar b -
          g.quotient P ar b * (g.proj P (armSource b) * (X (armSource b) *
            g.inc P (armSource b))) := by
    rw [g.stable_graph_iff P,Matrix.sub_mul,Matrix.mul_sub,sub_eq_zero,e,deltaAt,
      Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc (X _),g.restriction_commutes hp,
      Matrix.mul_assoc (matrixOf _ _),← Matrix.mul_assoc (g.proj P _) (matrixOf _ _),
      g.quotient_commutes hp,Matrix.mul_assoc (g.quotient _ _ _),
      Matrix.mul_assoc (g.proj P _) (_ * _) _,Matrix.mul_assoc (X _)]
  rw [mem_liftable,mem_attained]
  constructor
  · rintro ⟨D,hD⟩
    choose S hs using g.proj_section P
    let X := fun v => S v * D v * g.graphRead E v
    have hx (v) : g.proj P v * (X v * g.inc P v) = D v := by
      rw [show X v = _ from rfl,Matrix.mul_assoc _ (g.graphRead E v),g.graph_left,Matrix.mul_one,
        ← Matrix.mul_assoc,hs,Matrix.one_mul]
    exact ⟨X,fun b => (step X b).mpr (by rw [hx,hx,hD])⟩
  rintro ⟨X,hX⟩
  exact ⟨fun v => g.proj P v * (X v * g.inc P v),fun b => (step X b).mp (hX b)⟩

variable [CharZero K] [Fintype ι]

theorem liftable_ne_top (ht : (entryIdeal K (entries ar)).height = 1)
    (h : Balanced ar (g.packet P)) (hf : Fold ar (g.packet P))
    (ne : M ≠ 0) (hm : Intertwines (g.restriction P ar) (g.quotient P ar) M) :
    liftable (g.restriction P ar) (g.quotient P ar) M ≠ ⊤ := by
  obtain ⟨X,tx,ex⟩ := g.intertwiner_lift h.keep hm
  have nx : X ∉ linearSystem (g.packet P) (g.packet P) := by
    intro hx
    apply ne
    funext v
    exact (ex v).symm.trans ((g.stable_graph_iff P _).mp (hx v (Set.mem_univ _)))
  let N : Motions ι n E := fun b => X (armTarget b) * deltaAt ar X b
  let Y : Block.Family g.inside E := fun b =>
    g.graphRead E (armTarget b) * (deltaAt ar X b * g.inc P (armSource b))
  have hy (b) : g.inc P (armTarget b) * Y b = deltaAt ar X b * g.inc P (armSource b) := by
    rw [show Y b = _ from rfl,← Matrix.mul_assoc]
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec]
    apply g.graph_fix
    rw [← Matrix.mulVec_mulVec]
    apply tx b (Set.mem_univ _)
    rw [← g.inc_range]
    exact ⟨_,rfl⟩
  have e (b) : g.proj P (armTarget b) * (N b * g.inc P (armSource b)) =
      M (armTarget b) * Y b - (0 : Block.Family g.outside E) b * M (armSource b) := by
    rw [Pi.zero_apply,Matrix.zero_mul,sub_zero,← ex,Matrix.mul_assoc (g.proj P _),
      Matrix.mul_assoc (X _) (g.inc _ _),hy,show N b = _ from rfl,Matrix.mul_assoc (X _)]
  intro top
  apply obstruction_tangent ht h hf tx nx
  exact (g.liftable_iff_attained h.keep e).mp (by rw [top]; exact Submodule.mem_top)

theorem diagonal_derivative (ht : (entryIdeal K (entries ar)).height = 1)
    (h : Balanced ar (g.packet P)) (hf : Fold ar (g.packet P))
    (hd : (entryIdeal K (g.labels P ar)).height = 1)
    (ne : M ≠ 0) (hm : Intertwines (g.restriction P ar) (g.quotient P ar) M)
    {Y : Block.Family g.inside E} {T : Block.Family g.outside E} {N : Motions ι n E}
    (e : ∀ b, g.proj P (armTarget b) * (N b * g.inc P (armSource b)) =
      M (armTarget b) * Y b - T b * M (armSource b)) :
    (∃ D : Derivation K E E, D ∘ g.labels P ar = Sum.elim (values Y) (values T)) ↔
      N ∈ attained ar (g.packet P) := by
  rw [← constraint hd _ (g.liftable_ne_top ht h hf ne hm) (diff_liftable hm)]
  exact g.liftable_iff_attained h.keep e

end PacketChart

end ThreePlane.Exchange
