module

public import ThreeGlobal.ExchangeLRFastFixed
public import ThreeGlobal.ExchangeLRDPBound

/-! A positive charge for every attempted transition, including attempts producing no successors. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Fast.Cost

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

open DP
variable {s t h b : ℕ}

/-- Any binary charge. A charge B applies to one rectangle of each indicated size. -/
abbrev Fee := ∀ {k m : ℕ}, Product.Part k m → Product.Part k m → ℕ

def Fits (f : Fee) (n h b : ℕ) : Prop :=
  ∀ {k m : ℕ}, k+m ≤ n → k ≤ h → ∀ x y : Product.Part k m, f x y ≤ b

/-- One unit per attempted state/ticket pair. Charge *both* supports
even when the first is empty. The thunk in Fast.cross shares the second. -/
def pay (f : Fee) (a : Ticket n k m s t) (S : State ι n k m s t) :=
  1 + f S.left a.left + f S.right a.right

variable [DecidableEq ι]

def bill (f : Fee) (menu : Menu ι n k m s t) : List ι → ℕ
  | [] => 0
  | i :: l =>
    let v := DP.compute Product.transition Product.transition menu l
    ((menu i).map fun a => (v.map (pay f a)).sum).sum + bill f menu l

theorem items_bound {A : Type} (l : List A) (f : A → ℕ)
    (hf : ∀ x ∈ l, f x ≤ b) : (l.map f).sum ≤ l.length*b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ b]
    exact Nat.add_le_add (hf a List.mem_cons_self) (ih fun x g => hf x (List.mem_cons_of_mem _ g))

def holding (n h d : ℕ) := (d*n^2+1) * ((2*n+2)^h)^2

theorem holding_le {p v u : ℕ} (hp : p ≤ n^2) (hv : v ≤ 2*n+2) (hu : u ≤ h) (d : ℕ) :
    (d*p+1)*v.choose u ≤ holding n h d :=
  Nat.mul_le_mul (Nat.add_le_add (Nat.mul_le_mul_left _ hp) le_rfl)
    ((choose_small hv hu (by omega)).trans (Nat.le_self_pow (by decide) _))

theorem bill_le {f : Fee} (hf : Fits f n h b)
    (l : List ι) (menu : Menu ι n k m s t)
    (left : k+m ≤ n ∧ k ≤ h) (right : s+t ≤ n ∧ s ≤ h)
    (choices : ∀ i, (menu i).length ≤ (2*n+2)^(h+1))
    (bound : ∀ l, (DP.compute Product.transition Product.transition menu l).length ≤
      holding n h l.length) :
    bill f menu l ≤ amount n l.length h * (1+b+b) := by
  induction l with
  | nil => simp [bill,amount]
  | cons i l ih =>
    have one (a : Ticket n k m s t) (v : DP.State ι n k m s t) :
        pay f a v ≤ 1+b+b :=
      Nat.add_le_add (Nat.add_le_add le_rfl (hf left.1 left.2 _ _)) (hf right.1 right.2 _ _)
    have step :
        ((menu i).map fun a =>
          ((DP.compute Product.transition Product.transition menu l).map (pay f a)).sum).sum ≤
          ((2*n+2)^(h+1) * holding n h l.length) * (1+b+b) := by
      rw [Nat.mul_assoc]
      refine le_trans (items_bound (b := holding n h l.length*(1+b+b)) _ _ ?_)
        (Nat.mul_le_mul_right _ (choices i))
      intro a _
      exact (items_bound _ _ (fun v _ => one a v)).trans (Nat.mul_le_mul_right _ (bound l))
    rw [bill,List.length_cons]
    apply (Nat.add_le_add step ih).trans
    unfold amount holding
    rw [← Nat.add_mul,← Nat.add_mul,Nat.succ_mul l.length _,Nat.add_comm _ ((2*n+2)^(h+1))]
    gcongr
    omega


end ThreePlane.Compute.LR.Fast.Cost
