module

public import ThreeGlobal.BranchRankDivisorPoly
public import ThreeGlobal.BranchRankTangent

/-!
# An intertwiner on the rank divisor

In diagonal coordinates a collision carries the composite from the
second sheet to the quotient by the first to a morphism at the special
point. The tangent bound gives uniqueness up to scalar.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch Obstruction Block

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
    {n : ℕ} {r : VectorZ ι n} {ar : ι → Arrows n L} {a : ι → Arrows n E}

namespace PacketChart

variable (g : PacketChart K r)

def crossing (X Y : g.Graphs L) : VertexMaps g.inside g.outside L :=
  fun v => g.proj X v * g.inc Y v

theorem crossing_rank (X Y : g.Graphs L) (v) :
    ((g.crossing X Y v).rank : ℤ) = shift (g.packet Y) (g.packet X) v := by
  have h := dim_image (g.proj X v).mulVecLin (g.packet Y v) ⊥
  rw [Submodule.comap_bot,g.proj_kernel,bot_sup_eq,finrank_bot,Nat.cast_zero,sub_zero] at h
  rw [crossing,← Matrix.finrank_range_mulVecLin,Matrix.mulVecLin_mul,LinearMap.range_comp,
    g.inc_range]
  exact h.symm

theorem crossing_intertwines {X Y : g.Graphs L}
    (hx : preserved ar (g.packet X)) (hy : preserved ar (g.packet Y)) :
    Intertwines (g.restriction Y ar) (g.quotient X ar) (g.crossing X Y) := by
  intro b
  rw [crossing,crossing,Matrix.mul_assoc,← g.restriction_commutes hy,← Matrix.mul_assoc,
    g.quotient_commutes hx,Matrix.mul_assoc]

theorem crossing_ne (X Y : g.Graphs L)
    (hr : rk (g.packet X) = rk (g.packet Y)) (ne : g.packet X ≠ g.packet Y) :
    g.crossing X Y ≠ 0 := by
  intro h
  apply ne
  symm
  apply eq_of_rk_le _ hr.le
  intro v
  rw [← g.inc_range,← g.proj_kernel]
  rintro _ ⟨u,rfl⟩
  rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,Matrix.mulVec_mulVec]
  change g.crossing X Y v *ᵥ u = 0
  rw [h,Pi.zero_apply,Matrix.zero_mulVec]

theorem crossing_over (X Y : g.Graphs L) (U : g.Graphs E)
    (hx : preserved ar (g.packet X)) (hy : preserved ar (g.packet Y))
    (hr : rk (g.packet X) = rk (g.packet Y)) (ne : g.packet X ≠ g.packet Y)
    (l : L →ₐ[K] E) (e : l ∘ g.mixedTuple (g.parameters X ar) (g.parameters Y ar) =
      g.parameters U a) :
    ∃ M : VertexMaps g.inside g.outside E, M ≠ 0 ∧
      Intertwines (g.restriction U a) (g.quotient U a) M ∧
      ∀ v, ((M v).rank : ℤ) = shift (g.packet X) (g.packet Y) v := by
  let M : VertexMaps g.inside g.outside E := fun v => (g.crossing X Y v).map l
  refine ⟨M,?_,?_,?_⟩
  · intro z
    apply g.crossing_ne X Y hr ne
    funext v
    apply Matrix.map_injective l.injective
    change M v = (0 : Matrix _ _ L).map l
    rw [z,Pi.zero_apply,Matrix.map_zero _ (map_zero _)]
  · have h (b) : (g.restriction Y ar b).map l = g.restriction U a b :=
      Matrix.ext fun i j => congrFun e (g.inSlot ⟨b,i,j⟩)
    have k (b) : (g.quotient X ar b).map l = g.quotient U a b :=
      Matrix.ext fun i j => congrFun e (g.outSlot ⟨b,i,j⟩)
    intro b
    rw [← h,← k]
    exact Matrix.map_mul.symm.trans ((congrArg (fun N => Matrix.map N l)
      (g.crossing_intertwines hx hy b)).trans Matrix.map_mul)
  intro v
  have rank := ThreePlane.Bridge.fieldImage_finrank l (g.crossing X Y v).mulVecLin.range
  change finrank E ↥(Pair.extend l.toRingHom (g.crossing X Y v).mulVecLin.range) = _ at rank
  rw [extend_range,Matrix.finrank_range_mulVecLin,Matrix.finrank_range_mulVecLin] at rank
  change (M v).rank = _ at rank
  rw [rank,g.crossing_rank,shift,shift,hr,inf_comm]

theorem intertwiner_lift {U : g.Graphs E} (hu : preserved a (g.packet U))
    {M : VertexMaps g.inside g.outside E}
    (h : Intertwines (g.restriction U a) (g.quotient U a) M) :
    ∃ X ∈ tangents a (g.packet U), ∀ v, g.proj U v * (X v * g.inc U v) = M v := by
  choose S e using g.proj_section U
  let X := fun v => S v * M v * g.graphRead E v
  have eq (v) : g.proj U v * (X v * g.inc U v) = M v := by
    rw [show X v = _ from rfl,Matrix.mul_assoc _ (g.graphRead E v),g.graph_left,Matrix.mul_one,
      ← Matrix.mul_assoc,e,Matrix.one_mul]
  refine ⟨X,?_,eq⟩
  intro b _
  apply (g.stable_graph_iff U _).mpr
  change g.proj U (armTarget b) * (deltaAt a X b * g.inc U (armSource b)) = 0
  rw [deltaAt,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc,g.restriction_commutes hu,
    ← Matrix.mul_assoc (X _),Matrix.mul_assoc (matrixOf _ _),← Matrix.mul_assoc (g.proj U _)
    (matrixOf _ _),g.quotient_commutes hu,Matrix.mul_assoc (g.quotient _ _ _),
    ← Matrix.mul_assoc (g.proj U _),eq,eq,h b,sub_self]

theorem intertwiner_unique [Fintype ι] [CharZero K] {U : g.Graphs E}
    (ht : (entryIdeal K (entries a)).height = 1) (hu : Balanced a (g.packet U))
    {M N : VertexMaps g.inside g.outside E} (ne : M ≠ 0)
    (h : Intertwines (g.restriction U a) (g.quotient U a) M)
    (k : Intertwines (g.restriction U a) (g.quotient U a) N) :
    ∃ c : E, N = c • M := by
  obtain ⟨X,tx,ex⟩ := g.intertwiner_lift hu.keep h
  obtain ⟨Y,ty,ey⟩ := g.intertwiner_lift hu.keep k
  have nx : X ∉ linearSystem (g.packet U) (g.packet U) := by
    intro hx
    apply ne
    funext v
    exact (ex v).symm.trans ((g.stable_graph_iff U _).mp (hx v (Set.mem_univ _)))
  obtain ⟨c,hc⟩ := scalar_tangent ht hu tx nx ty
  refine ⟨c,funext fun v => ?_⟩
  have eq := (g.stable_graph_iff U _).mp (hc v (Set.mem_univ _))
  rw [Pi.sub_apply,Pi.smul_apply,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,
    Matrix.mul_smul,ex,ey,sub_eq_zero] at eq
  exact eq

end PacketChart

end ThreePlane.Exchange
