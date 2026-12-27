module

public import ThreeGlobal.ExchangeGridAcross
public import ThreeGlobal.ExchangeGridAction

/-!
# Recognizing permutations from pair and equilateral ranks
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch Block Obstruction Wreath
open Relation Letters Equiv

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K E] [Algebra K L]
    {n : ℕ} {r b : VectorZ ι n} {ar : ι → Arrows n L} {u : ι → Arrows n E}
    {H P : Packet ι n L} {t d : VectorZ ι n} {f : Fiber ar r → Fiber ar t}

variable {X Y Z V W : Fiber ar r} {xs : List (ℕ × ℕ)} {z : Fiber ar r → Fiber ar r → ℕ}
    {c : ℕ}

/-- Only ask about triples with all pair values equal. -/
def ByRanks {Ω A B : Type} (p : Ω → Ω → A) (t : Ω → Ω → Ω → B) (σ : Perm Ω) : Prop :=
  (∀ x y, p (σ x) (σ y) = p x y) ∧
    ∀ x y u, p x y = p x u → p x y = p y u → t (σ x) (σ y) (σ u) = t x y u

def centralPair (X Y : Fiber ar r) := rk (X.val ⊓ Y.val) none

def centralThree (X Y Z : Fiber ar r) := rk (X.val ⊓ Y.val ⊓ Z.val) none

theorem ranks_of_action (g : fixing K ar) :
    ByRanks centralPair centralThree (action K ar r g) := by
  constructor
  · intro X Y
    rw [centralPair,centralPair,action_val,action_val,← map_inf,rk_move]
  intro X Y Z _ _
  rw [centralThree,centralThree,action_val,action_val,action_val,← map_inf,← map_inf,rk_move]

variable {σ : Perm (Fiber ar r)}

theorem ByRanks.preserves_dist (h : ByRanks centralPair centralThree σ) (X Y) :
    dist₀ (σ X) (σ Y) = dist₀ X Y := by
  rw [dist₀,dist₀,shift,shift,(σ X).property.2,X.property.2,Pi.sub_apply,Pi.sub_apply]
  exact congrArg (r none - ·) (h.1 X Y)

theorem ByRanks.preserves_num (h : ByRanks centralPair centralThree σ)
    (a : OrderedNumbers (action K ar r) xs dist₀ z) (X Y) :
    z (σ X) (σ Y) = z X Y := by
  apply le_antisymm <;> apply le_of_not_gt <;>
    rw [← a.2,h.preserves_dist] <;> exact lt_irrefl _

theorem Edge.central (xy : Edge b X Y) : centralPair X Y = (r - b) none :=
  congrFun xy.ranks.1 none

theorem ByRanks.correct (h : ByRanks centralPair centralThree σ) (g : fixing K ar)
    (gx : action K ar r g (σ X) = X) (gy : action K ar r g (σ Y) = Y)
    (xy : Edge b X Y) (xz : Edge b X Z) (yz : Edge b Y Z) :
    centralThree X Y Z = centralThree X Y (action K ar r g (σ Z)) := by
  have eq := xy.central.trans xz.central.symm
  have en := xy.central.trans yz.central.symm
  have fixed := (ranks_of_action (r := r) g).2 (σ X) (σ Y) (σ Z)
    (by rw [h.1,h.1,eq]) (by rw [h.1,h.1,en])
  rw [gx,gy,h.2 _ _ _ eq en] at fixed
  exact fixed.symm

end ThreePlane.Exchange
