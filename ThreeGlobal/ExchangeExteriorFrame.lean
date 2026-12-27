module

public import ThreeGlobal.ExchangeExteriorMotion
import Mathlib.Algebra.CharZero.Infinite

/-!
# Realizing the rectangle in marked coordinates

For an ordinary pair the mixed differential is onto. At a pair of
critical packets over a height-one arrow tuple the two images of the
ambient tangent maps agree. Surjectivity on the rectangle would then
make every ambient motion attainable, a contradiction.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch Block Obstruction

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K E] [Algebra K L]
    {n : ℕ} {r b : VectorZ ι n} {ar : ι → Arrows n L} {u : ι → Arrows n E}
    {H P : Packet ι n L} {s t : ArmVertex ι n → ℕ}

namespace PacketChart

variable {g : PacketChart K r} {X : g.Graphs L}

def exterior (hx : preserved ar (g.packet X)) {m l : VectorZ ι n}
    {a : Chart K g.inside m} {x : a.Slot → L} {c : Chart K g.outside l} {y : c.Slot → L}
    (hm : a.outer x = g.restriction X ar)
    (ha : ∀ v, (a.gauge v).plane (a.gr x v) = g.insidePart X P v)
    (hn : c.outer y = g.quotient X ar)
    (hc : ∀ v, (c.gauge v).plane (c.gr y v) = g.outsidePart X P v) :
    Exterior ar (g.packet X) P (a.family x true) (c.family y false) where
  inc v := g.inc X v * a.incl x v
  proj v := c.project y v * g.proj X v
  back v := a.retract v * g.pull L v
  lift v := g.push L v * c.push v
  first v := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (g.pull _ _),g.pull_inc,Matrix.one_mul,a.retract_incl]
  second v := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (g.proj _ _),g.proj_push,Matrix.one_mul,c.project_push]
  range v := by
    rw [mulVecLin_mul,LinearMap.range_comp,a.incl_range,ha,insidePart,below,
      Submodule.map_comap_eq,g.inc_range,Pi.inf_apply]
  ker v := by
    rw [mulVecLin_mul,LinearMap.ker_comp,c.project_kernel,hc,outsidePart,above,
      Submodule.comap_map_eq,g.proj_kernel,Pi.sup_apply,sup_comm]
  inner e := by
    rw [← Matrix.mul_assoc,g.restriction_commutes hx,← hm,Matrix.mul_assoc,a.incl_move,
      Matrix.mul_assoc]
  outer e := by
    rw [Matrix.mul_assoc,g.quotient_commutes hx,← hn,← Matrix.mul_assoc,c.project_move,
      Matrix.mul_assoc]

theorem exterior_sizes (X : g.Graphs L) (P : Packet ι n L)
    (a : Chart K g.inside (ranks (g.insidePart X P)))
    (c : Chart K g.outside (ranks (g.outsidePart X P))) :
    asInt (a.size true) = rk (g.packet X ⊓ P) ∧
    asInt (c.size false) = dims ι n - rk (g.packet X ⊔ P) := by
  have nonneg {w : ArmVertex ι n → ℕ} (M : Subspaces w L) : 0 ≤ ranks M :=
    fun _ => Int.natCast_nonneg _
  constructor
  · rw [a.size_true (nonneg _),g.insidePart_ranks,inf_comm]
  rw [c.size_false (nonneg _),g.outsidePart_ranks,g.rank_outside X,rk_sup,inf_comm]
  abel

end PacketChart

variable [Fintype ι] [CharZero K]

theorem Branch.exterior_not_solvable (ht : (entryIdeal K (entries ar)).height = 1)
    (hh : preserved ar H) (hp : preserved ar P)
    (ch : attained ar H ≠ ⊤) (cp : attained ar P ≠ ⊤) :
    ¬ Solves ar ⊥ (H ⊓ P) (H ⊔ P) ⊤ := by
  intro h
  apply ch
  apply top_unique
  intro N _
  obtain ⟨X,_,_,eq⟩ := h N (fun a x hx => by
    change x = 0 at hx
    rw [hx,Matrix.mulVec_zero]
    exact Submodule.zero_mem _) (fun _ _ _ => Submodule.mem_top)
  have w : N - Profile.delta ar X ∈ attained ar H := attained_between ht hh hp cp eq
  have u : Profile.delta ar X ∈ attained ar H :=
    (mem_attained _).mpr ⟨X,fun a => (show Profile.delta ar X a = deltaAt ar X a from rfl) ▸
      by simp⟩
  simpa only [sub_add_cancel] using (attained ar H).add_mem w u

end ThreePlane.Exchange
