module

public import ThreeGlobal.ExchangeLRChoicesArm

/-!
# Local candidates for the three extremal ranks

These generators depend on the center, one arm, and the fixed input
vectors. No choices on other arms are needed. They enumerate candidates
for the later Euler and product tests. Membership is necessary, and by
itself makes no assertion of simultaneous realizability.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Choices

open ThreePlane.Exchange ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Algorithm.Joint.Fast

variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}

def meetRule (r : VectorZ ι n) (b : ArmArrow ι n) : Rule :=
  let s := armSource b
  let t := armTarget b
  ⟨meetMin r s, r s, r t - r s⟩

def lowerRule (r c : VectorZ ι n) (b : ArmArrow ι n) : Rule :=
  let s := armSource b
  let t := armTarget b
  let cap := if c s ≤ c t then r t - r s else dims ι n t
  ⟨0,r s,if t ≠ none ∧ c (above t) < c t then 0 else cap⟩

def upperRule (r w : VectorZ ι n) (b : ArmArrow ι n) : Rule :=
  let s := armSource b
  let t := armTarget b
  let cap := if prior w s < w s then dims ι n t - dims ι n s else dims ι n t
  ⟨r s,dims ι n s,if t ≠ none ∧ w t ≤ w s then min (r t - r s) cap else cap⟩

theorem meet_band (r p : VectorZ ι n) (b : ArmArrow ι n) :
    (meetRule r b).bounds (p (armTarget b)) = meetLimits r b p := rfl

theorem lower_band (r c p : VectorZ ι n) (b : ArmArrow ι n) :
    (lowerRule r c b).bounds (p (armTarget b)) = lowerLimits r c b p := rfl

theorem upper_band (r w p : VectorZ ι n) (b : ArmArrow ι n) :
    (upperRule r w b).bounds (p (armTarget b)) = upperLimits r w b p := rfl

def meet (r : VectorZ ι n) (z : ℤ) (i : ι) : List (Fin (n+1) → ℤ) :=
  arm (meetRule r) z i

def lower (r c : VectorZ ι n) (z : ℤ) (i : ι) : List (Fin (n+1) → ℤ) :=
  arm (lowerRule r c) z i

def upper (r w : VectorZ ι n) (z : ℤ) (i : ι) : List (Fin (n+1) → ℤ) :=
  arm (upperRule r w) z i

variable [Fintype ι] {ar : ι → Arrows n L} {r c w : VectorZ ι n}

theorem mem_meet [CharZero K] (q : Problem K ar r) (X Y : Fiber ar r) (i : ι) :
    (fun j => rk (X.val ⊓ Y.val) (some (i,j))) ∈ meet r (rk (X.val ⊓ Y.val) none) i :=
  mem_arm (meetRule r) (rk (X.val ⊓ Y.val)) (fun b =>
    ⟨rk_nonneg _ _,meet_available q X Y b _ (fun _ _ => rfl)⟩) i

theorem mem_lower (q : Problem K ar r) (X : Fiber ar r) {U : Packet ι n L}
    (h : Lower ar X.val c U) (i : ι) :
    (fun j => rk U (some (i,j))) ∈ lower r c (rk U none) i :=
  mem_arm (lowerRule r c) (rk U) (fun b =>
    ⟨rk_nonneg _ _,lower_available q X h b _ (fun _ _ => rfl)⟩) i

theorem mem_upper (q : Problem K ar r) (X : Fiber ar r) {R : Packet ι n L}
    (h : Upper ar X.val w R) (i : ι) :
    (fun j => rk R (some (i,j))) ∈ upper r w (rk R none) i :=
  mem_arm (upperRule r w) (rk R) (fun b =>
    ⟨rk_nonneg _ _,upper_available q X h b _ (fun _ _ => rfl)⟩) i

end ThreePlane.Compute.LR.Choices
