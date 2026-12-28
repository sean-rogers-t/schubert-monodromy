module

public import ThreeGlobal.ExchangeLRSaturateDegree
public import ThreeGlobal.ExchangeLRJoint
public import ThreeGlobal.ExchangeAlgorithmDepth

/-! Use Jacobian incidence decisions and ordinary LR degrees at every stage of the tower. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Engine

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

structure Search (ι : Type) (n : ℕ) where
  meet : VectorZ ι n → VectorZ ι n
  low : VectorZ ι n → VectorZ ι n → VectorZ ι n
  high : VectorZ ι n → VectorZ ι n → VectorZ ι n

variable [Fintype ι] [Encodable ι] [DecidableEq ι] {d : ℕ}

def mixed (ι : Type) [Fintype ι] [Encodable ι] [DecidableEq ι] (n : ℕ) : Search ι n :=
  ⟨Joint.meetRank,Joint.lowerRank,Joint.upperRank⟩

structure Correct (S : Search ι n) : Prop where
  outputs : ∀ {K L : Type} [Field K] [Field L] [Algebra K L] [CharZero K] [IsAlgClosed L]
    {ar : ι → Arrows n L} {r b : VectorZ ι n} (_q : Problem K ar r) (_m : Minimum ar r b)
    {X Y : Fiber ar r} (_e : Edge b X Y) {U R : Packet ι n L} (_w : Window ar X.val Y.val U R),
    S.meet r = rk (X.val ⊓ Y.val) ∧
    S.low r (dims ι n - rk (X.val ⊔ Y.val)) = rk U ∧
    S.high r (rk (X.val ⊓ Y.val) + rk U) = rk R

theorem mixed_correct : Correct (mixed ι n) := by
  constructor
  intro K L _ _ _ _ _ ar r b q m X Y e U R w
  exact ⟨Joint.nearest q m e,Joint.greatest q (X := X) w.low,
    Joint.least q (X := X) w.high⟩

def jump (e : Fin d ≃ ι) (t β : VectorZ ι n) (D : ℕ) : VectorZ ι n × ℕ × ℕ :=
  if β none = 0 then (t,D / Saturate.degree e t,1)
  else nextRank t β D 0 (Saturate.degree e (t-β)) (Saturate.degree e (t+β))

omit [Encodable ι] [DecidableEq ι] in
theorem jump_eq (e : Fin d ≃ ι) (t β : VectorZ ι n) (D : ℕ) :
    jump e t β D = nextRank t β D (Saturate.degree e t)
      (Saturate.degree e (t-β)) (Saturate.degree e (t+β)) := by
  by_cases c : β none = 0 <;> simp [jump,nextRank,c]

def reduce (S : Search ι n) (e : Fin d ≃ ι) (r : VectorZ ι n) (D : ℕ) :
    VectorZ ι n × ℕ × ℕ :=
  let a := S.meet r
  let α := S.low r (dims ι n - (r + r - a))
  let y := S.high r (a+α) - r
  jump e (α+y) (α-a-y) D

theorem reduce_eq [CharZero K] [IsAlgClosed L] {S : Search ι n}
    (ok : Correct S) (lab : Fin d ≃ ι) (q : Problem K ar r) [Nontrivial (Fiber ar r)] :
    reduce S lab r (Algorithm.degree r) = Algorithm.reduce r := by
  obtain ⟨b,m⟩ := q.minimum
  obtain ⟨X,Y,e⟩ := m.attains
  obtain ⟨U,R,w⟩ := window_exists q.free X.property.1 Y.property.1
  have h := X.balanced q.zero
  have p := Y.balanced q.zero
  have hm := nearest q m e
  have hl := greatest q (X := X) w.low
  have hu := least q (X := X) w.high
  let t := rk U + (rk R-r)
  let β := rk U - (r-b) - (rk R-r)
  have ct : core X.val Y.val U R = β := by
    rw [core,show shift X.val Y.val = b from e]
    unfold β
    abel
  have ht : Problem K ar t := by
    obtain ⟨lo,up⟩ := swap_cuts q.free h p w
    have hr := cut_rk lo up
    rw [X.property.2] at hr
    exact ⟨q.free,by
      have hz := (swap_zero q.free h p w).1.zero
      rw [hr] at hz
      exact hz⟩
  have iso : Isotropic t β := by
    have hz := core_table q.free h p (Y.property.2.trans X.property.2.symm) w
    dsimp only at hz
    rw [ct,X.property.2] at hz
    exact ⟨hz.1,hz.2.1,hz.2.2⟩
  have neg : Problem K ar (t-β) := Way.lower.problem ht iso
  have pos : Problem K ar (t+β) := Way.upper.problem ht iso
  obtain ⟨h₁,h₂,h₃⟩ := ok.outputs q m e w
  dsimp only [reduce,Algorithm.reduce]
  rw [hm,h₁,show r+r-rk (X.val ⊓ Y.val) = rk (X.val ⊔ Y.val) by
    rw [rk_sup,X.property.2,Y.property.2],hl,h₂,hu,h₃,e.ranks.1]
  rw [jump_eq,Saturate.reference ht lab,Saturate.reference neg lab,Saturate.reference pos lab]

end ThreePlane.Compute.LR.Engine
