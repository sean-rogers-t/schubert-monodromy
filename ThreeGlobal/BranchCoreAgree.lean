module

public import ThreeGlobal.BranchCoreNormalize
public import ThreeGlobal.ExchangeRecursion

/-!
# Comparing either orientation with the common tangent restriction
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open ThreePlane.Bridge ThreePlane.Affine ThreePlane.Frame
namespace Branch

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R] [Algebra K R]
    [Algebra K L] [Algebra K E] {n m : ℕ} {r t : VectorZ ι n}



open ThreePlane.Cover
open scoped IntermediateField.algebraAdjoinAdjoin
variable {ar : ι → Arrows n L} {a : ι → Arrows n E} {f : fixing K ar}
    {j : R →ₐ[K] L} {ρ : R →ₐ[K] E} {X Y : Fiber ar r}

namespace Duo


variable [IsDomain R] [IsLocalHom ρ] {u : R} {d : Duo f j ρ X} {e : Duo f j ρ Y}
    {I S : Packet ι n E}

/-- The sum has its special dimension at every vertex. The two
balanced ranks may be different. -/
def Flat {Y : Fiber ar t} (d : Duo f j ρ X) (e : Duo f j ρ Y) : Prop :=
  rk (X.val ⊔ Y.val) = rk (d.special ⊔ e.special)

theorem Flat.agree {Y : Fiber ar t} {e : Duo f j ρ Y}
    (h : Flat d e) (hj : Function.Injective j) (hu : u ≠ 0)
    (p : d.Normalized u) (q : e.Normalized u)
    (lo : I ≤ d.special ⊓ e.special) (hi : d.special ⊔ e.special ≤ S) :
    p.vel - q.vel ∈ linearSystem I S := by
  have flat : rk (d.g.evalAt d.U j ⊔ e.g.evalAt e.U j) =
      rk (d.g.evalAt d.U ρ ⊔ e.g.evalAt e.U ρ) := by
    rw [d.first,e.first]
    exact h
  have eq : rk (d.g.evalAt d.V j ⊔ e.g.evalAt e.V j) =
      rk (d.g.evalAt d.U j ⊔ e.g.evalAt e.U j) := by
    rw [d.first,e.first,d.second,e.second,action_val,action_val,← map_sup,rk_move]
  intro v _ x hx
  exact hi v (PacketChart.flat_comparison hj hu d.same e.same flat eq v
    (p.Z v) (q.Z v) (p.eq v) (q.eq v) x (lo v hx))

omit [IsDomain R] in
theorem lower {Y : Fiber ar t} (d : Duo f j ρ X) (e : Duo f j ρ Y) :
    rk (d.special ⊔ e.special) ≤ rk (X.val ⊔ Y.val) := by
  rw [← d.first,← e.first]
  exact PacketChart.sum_decreases _ _ j ρ

omit [IsDomain R] [IsLocalHom ρ] in
theorem shift_as_sum (X Y : Fiber ar r) :
    shift X.val Y.val = rk (X.val ⊔ Y.val) - r := by
  have h := rk_sup_sub Y.val X.val
  rw [sup_comm,Y.property.2,inf_comm] at h
  exact h.symm

omit [IsDomain R] in
theorem Flat.strict [Fintype ι] [CharZero K] [IsAlgClosed L] (h : Flat d e) (q : Problem K ar r)
    (iv : Function.Involutive (action K ar r f)) (op : ¬ Flat (d.rev iv) e) :
    dist₀ X Y < dist₀ (action K ar r f X) Y := by
  have le := (d.rev iv).lower e
  rw [rev_special,← (show rk (X.val ⊔ Y.val) = _ from h)] at le
  apply lt_of_le_of_ne
  · rw [dist₀,dist₀,shift_as_sum,shift_as_sum,Pi.sub_apply,Pi.sub_apply]
    exact (sub_le_sub_iff_right _).mpr (le none)
  intro h'
  have e' := q.gap X Y (action K ar r f X) Y h'
  rw [shift_as_sum,shift_as_sum,sub_left_inj] at e'
  apply op
  rw [Flat,rev_special,← e']
  exact h

end Duo

end Branch

end ThreePlane.Exchange
