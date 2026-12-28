module

public import ThreeGlobal.ExchangeLRRepeatSymmetry

/-!
# Equal input arms force equal output arms

A relabeled witness still passes the same packet existence predicates.
At fixed central intersection the gap theorem forces the whole rank
vector. For the other searches the distinguished witness is pointwise
extremal, so swapping the two arms forces equality in both directions.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Repeat

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm Algorithm.Joint.Fast

variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {ar : ι → Arrows n L} {r w : VectorZ ι n} {U R : Packet ι n L}
    [Fintype ι] [Encodable ι] [DecidableEq ι] [CharZero K] [IsAlgClosed L]

theorem grouped_meet (q : Problem K ar r) (X Y : Fiber ar r) :
    Grouped r (rk (X.val ⊓ Y.val)) := by
  intro i j h
  let σ := Equiv.swap i j
  have fixed : change σ r = r := (grouped_self r).swap h
  have ok : Joint.pair (change σ r) (change σ r) (change σ (rk (X.val ⊓ Y.val))) = true := by
    apply (Joint.pair_iff (free σ q.free) _ _ _).mpr
    exact ⟨move σ X,move σ Y,(congrArg rk (packet_inter σ X.val Y.val)).trans
      (rank_packet σ _)⟩
  rw [fixed] at ok
  obtain ⟨A,B,e⟩ := (Joint.pair_iff q.free _ _ _).mp ok
  have eq := q.gap A B X Y (by
    rw [shift,shift,A.property.2,X.property.2,e]
    rfl)
  rw [shift,shift,A.property.2,X.property.2,e] at eq
  exact eq_row (sub_right_inj.mp eq).le

private theorem nested_change (σ : Equiv.Perm ι) (q : Problem K ar r)
    {a b : VectorZ ι n} (X : Fiber ar a) (Y : Fiber ar b) (le : X.val ≤ Y.val) :
    Joint.nested (change σ a) (change σ b) = true :=
  (Joint.nested_iff (free σ q.free) _ _).mpr ⟨move σ X,move σ Y,packet_le σ le⟩

theorem grouped_lower (q : Problem K ar r) {X : Fiber ar r}
    (u : Lower ar X.val w U) (g : Grouped r w) : Grouped r (rk U) := by
  intro i j h
  let σ := Equiv.swap i j
  have fixed : change σ r = r := (grouped_self r).swap h
  have weight : change σ w = w := g.swap h
  have ok := nested_change σ q (a := rk U) ⟨U,u.keep,rfl⟩ X u.le
  rw [fixed] at ok
  have e := change_euler σ (rk U) w
  rw [weight,u.zero] at e
  have f := change_euler σ (rk U) (r-rk U)
  rw [change_sub,fixed,lower_euler q X u] at f
  exact eq_row (lower_best q X u (change σ (rk U))
    (Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨e,f⟩,ok⟩))

theorem grouped_upper (q : Problem K ar r) {X : Fiber ar r}
    (u : Upper ar X.val w R) (g : Grouped r w) : Grouped r (rk R) := by
  intro i j h
  let σ := Equiv.swap i j
  have fixed : change σ r = r := (grouped_self r).swap h
  have weight : change σ w = w := g.swap h
  have ok := nested_change σ q X (b := rk R) ⟨R,u.keep,rfl⟩ u.le
  rw [fixed] at ok
  have e := change_euler σ w (dims ι n-rk R)
  rw [weight,change_sub,change_dims,u.zero] at e
  have f := change_euler σ (rk R-r) (dims ι n-rk R)
  rw [change_sub,change_sub,fixed,change_dims,upper_euler q X u] at f
  have le := upper_best q X u (change σ (rk R))
    (Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨e,f⟩,ok⟩)
  funext b
  have hi : row (rk R) i b ≤ row (rk R) (Equiv.swap i j i) b := le (some (i,b))
  have hj : row (rk R) j b ≤ row (rk R) (Equiv.swap i j j) b := le (some (j,b))
  rw [Equiv.swap_apply_left] at hi
  rw [Equiv.swap_apply_right] at hj
  exact le_antisymm hi hj

theorem grouped_exterior (q : Problem K ar r) (X Y : Fiber ar r) :
    Grouped r (dims ι n - rk (X.val ⊔ Y.val)) := by
  rw [rk_sup,X.property.2,Y.property.2]
  exact (grouped_dims r).sub (((grouped_self r).add (grouped_self r)).sub
    (grouped_meet q X Y))

theorem grouped_window (q : Problem K ar r) (X Y : Fiber ar r)
    (w : Window ar X.val Y.val U R) :
    Grouped r (rk (X.val ⊓ Y.val) + rk U) :=
  (grouped_meet q X Y).add (grouped_lower q (X := X) w.low (grouped_exterior q X Y))

end ThreePlane.Compute.LR.Repeat
