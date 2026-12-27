module

public import ThreeGlobal.ExchangePairLink
public import ThreeGlobal.ExchangeMinimum
import Mathlib.Algebra.CharZero.Infinite

/-!
# Orbit classification of pairs of packets

For any balanced problem on independent arrows, the Galois orbit
of an ordered pair is determined by its vertexwise intersection ranks,
and already by the central intersection rank.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Frame

variable {K L ι : Type} [Field K] [Field L] [Algebra K L]
  {n : ℕ} {ar : ι → Arrows n L} {r : VectorZ ι n}

namespace PacketChart

variable (g p : PacketChart K r)

private theorem as_family (X Y : Fiber ar r)
    (A : g.Graphs L) (B : p.Graphs L)
    (ha : g.packet A = X.val) (hb : p.packet B = Y.val) :
    ∃ z : Family r L, z.ar = ar ∧ z.leftAt = X.val ∧ z.rightAt = Y.val := by
  have hl (v : ArmVertex ι n) : Good (r v).toNat (X.val v) := by
    rw [← ha]
    exact (g.gauge v).good (A v)
  have ht (v : ArmVertex ι n) : Good (r v).toNat (Y.val v) := by
    rw [← hb]
    exact (p.gauge v).good (B v)
  refine ⟨{
    ar := ar
    H := X.val none
    P := Y.val none
    goodH := hl none
    goodP := ht none
    left := fun i =>
      { W := fun j => X.val (some (i, j))
        good := fun j => hl (some (i, j))
        step := fun j => X.property.1 (i, some j)
        terminal := X.property.1 (i, none) }
    right := fun i =>
      { W := fun j => Y.val (some (i, j))
        good := fun j => ht (some (i, j))
        step := fun j => Y.property.1 (i, some j)
        terminal := Y.property.1 (i, none) } }, rfl, ?_, ?_⟩
  · funext v
    rcases v with _ | ⟨i, j⟩ <;> rfl
  funext v
  rcases v with _ | ⟨i, j⟩ <;> rfl

private theorem move_graphs (σ : L ≃ₐ[K] L) (A C : g.Graphs L)
    (e : ∀ t, σ (g.graphValues A t) = g.graphValues C t) (v : ArmVertex ι n) :
    conjugatePlane σ (g.packet A v) = g.packet C v := by
  have eq : (A v).map σ.toAlgHom = C v := by
    ext i j
    exact e ⟨v, i, j⟩
  rw [conjugatePlane_eq_fieldImage]
  exact ((g.gauge v).plane_map (A v) σ.toAlgHom).symm.trans (congrArg (g.gauge v).plane eq)

end PacketChart

variable [Fintype ι] [CharZero K] [IsAlgClosed L]

/-- The shift vector classifies ordered pairs up to the action fixing all arrows. -/
theorem Problem.pair_transitive (q : Problem K ar r) (X Y Z W : Fiber ar r)
    (he : shift X.val Y.val = shift Z.val W.val) :
    ∃ g : fixing K ar, action K ar r g X = Z ∧ action K ar r g Y = W := by
  obtain ⟨g, A, C, ha, hc⟩ := PacketChart.common K X.property.2 Z.property.2
  obtain ⟨p, B, E, hb, hd⟩ := PacketChart.common K Y.property.2 W.property.2
  obtain ⟨x, hx, hxl, hxr⟩ := g.as_family p X Y A B ha hb
  obtain ⟨y, hy, hyl, hyr⟩ := g.as_family p Z W C E hc hd
  have eq : Profile.code x = Profile.code y := by
    rw [shift, shift, X.property.2, Z.property.2] at he
    have hm := sub_right_injective he
    funext v
    rw [Profile.code, Profile.code, hxl, hxr, hyl, hyr]
    exact Int.ofNat_inj.mp (congrFun hm v)
  have hk := g.pair_kernel_of_code p x y A C B E
    (hxl.trans ha.symm) (hxr.trans hb.symm) (hyl.trans hc.symm) (hyr.trans hd.symm)
    (by rw [hx]; exact q.free) (by rw [hy]; exact q.free)
    ((rk_nonneg X.val).trans_eq X.property.2) q.zero eq
  rw [hx, hy] at hk
  obtain ⟨σ, hσ⟩ := Moving.move_tuple_of_ker hk
  let f : fixing K ar := ⟨σ, fun t => hσ (.inl t)⟩
  refine ⟨f, Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [action_val, ← ha, ← hc]
    exact funext (g.move_graphs σ A C (fun t => hσ (.inr (.inl t))))
  rw [action_val, ← hb, ← hd]
  exact funext (p.move_graphs σ B E (fun t => hσ (.inr (.inr t))))

/-- The central shift alone determines the orbit of an ordered pair. -/
theorem Problem.pair_center (q : Problem K ar r) (X Y Z W : Fiber ar r)
    (he : shift X.val Y.val none = shift Z.val W.val none) :
    ∃ g : fixing K ar, action K ar r g X = Z ∧ action K ar r g Y = W :=
  q.pair_transitive X Y Z W (q.gap X Y Z W he)

end ThreePlane.Exchange
