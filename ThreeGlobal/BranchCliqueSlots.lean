module

public import ThreeGlobal.BranchClique
public import ThreeGlobal.BranchLabelTest
import all ThreeGlobal.ExchangeLocalChart

/-!
# Parameter dimensions for two marked subobjects

Mark T first. The intersection I in T and image J in the quotient have
their own chart parameters. A lift is a map J → T/I at each vertex.
On each arrow the component from J to T/I of the extension is determined
by the lifting equation. All other extension entries are free.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {a b r t : VectorZ ι n} {d d' : ArmVertex ι n → ℕ}

namespace Block

abbrev ExtensionIndex (d d' : ArmVertex ι n → ℕ) :=
  Σ e : ArmArrow ι n, Fin (d (armTarget e)) × Fin (d' (armSource e))

namespace Chart

variable (g : Chart K d a) (h : Chart K d' b)

abbrev LiftSlot :=
  (Σ v : ArmVertex ι n, Fin (g.size false v) × Fin (h.size true v)) ⊕
  (ExtensionIndex (g.size true) (h.size true) ⊕
    ExtensionIndex (g.size false) (h.size false) ⊕
    ExtensionIndex (g.size true) (h.size false))

abbrev PairSlot := (g.Slot ⊕ h.Slot) ⊕ g.LiftSlot h

theorem size_true (ha : 0 ≤ a) : asInt (g.size true) = a := by
  funext v
  change (Fintype.card (g.Dom v) : ℤ) = a v
  rw [show Fintype.card (g.Dom v) = (a v).toNat from (g.gauge v).size,
    Int.toNat_of_nonneg (ha v)]

theorem size_false (ha : 0 ≤ a) : asInt (g.size false) = asInt d - a := by
  rw [g.size_sum,g.size_true ha,add_sub_cancel_left]

variable [Fintype ι]

theorem lift_card (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Nat.card (g.LiftSlot h) : ℤ) =
      Nat.card (ExtensionIndex d d') + euler b (asInt d - a) := by
  classical
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  simp only [LiftSlot,ExtensionIndex,Fintype.card_sum,Fintype.card_sigma,Fintype.card_prod,
    Fintype.card_fin,Nat.cast_add,Nat.cast_sum,Nat.cast_mul,euler]
  have st (v) : (g.size true v : ℤ) = a v := congrFun (g.size_true ha) v
  have sf (v) : (g.size false v : ℤ) = (asInt d - a) v := congrFun (g.size_false ha) v
  have ut (v) : (h.size true v : ℤ) = b v := congrFun (h.size_true hb) v
  have uf (v) : (h.size false v : ℤ) = (asInt d' - b) v := congrFun (h.size_false hb) v
  simp only [st,sf,ut,uf,← Finset.sum_add_distrib,mul_comm ((asInt d - a) _) (b _)]
  have eq (e : ArmArrow ι n) :
      a (armTarget e) * b (armSource e) +
        ((asInt d - a) (armTarget e) * (asInt d' - b) (armSource e) +
          a (armTarget e) * (asInt d' - b) (armSource e)) =
      (d (armTarget e) : ℤ) * d' (armSource e) -
        b (armSource e) * (asInt d - a) (armTarget e) := by
    simp only [Pi.sub_apply,asInt]
    ring
  simp only [eq,Finset.sum_sub_distrib]
  abel

theorem pair_card (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Nat.card (g.PairSlot h) : ℤ) =
      Nat.card (Index d ⊕ Index d' ⊕ ExtensionIndex d d') +
        (euler a (asInt d - a) + euler b (asInt d' - b) + euler b (asInt d - a)) := by
  classical
  rw [PairSlot,Nat.card_sum,Nat.card_sum (α := g.Slot) (β := h.Slot),
    Nat.card_sum (α := Index d),Nat.card_sum (α := Index d')]
  simp only [Nat.cast_add,g.card_slot ha,h.card_slot hb,g.lift_card h ha hb]
  abel

end Chart

end Block

open Block

variable [Fintype ι] (g : Block.Chart K d a) (h : Block.Chart K d' (r-a))

theorem CliqueEuler.orthogonal (e : CliqueEuler r t a) (ha : 0 ≤ a) (hb : 0 ≤ r-a)
    (hd : asInt d = t) (hd' : asInt d' = dims ι n - t) : g.Orthogonal h := by
  intro i k
  have eq : dims ι n - t - (r-a) = dims ι n - t - r + a := by abel
  cases i <;> cases k <;>
    simp only [g.size_true ha,g.size_false ha,h.size_true hb,h.size_false hb,hd,hd',eq,
      e.left_sub,e.left_quot,e.right_sub,e.right_quot]

theorem CliqueEuler.pair_card (e : CliqueEuler r t a) (ha : 0 ≤ a) (hb : 0 ≤ r-a)
    (hd : asInt d = t) (hd' : asInt d' = dims ι n - t)
    (hr : euler r (dims ι n - r) = 0) :
    Nat.card (g.PairSlot h) = Nat.card (Index d ⊕ Index d' ⊕ ExtensionIndex d d') := by
  have eq := g.pair_card h ha hb
  rw [hd,hd',e.residual hr,add_zero] at eq
  exact Int.ofNat_inj.mp eq

end ThreePlane.Exchange
