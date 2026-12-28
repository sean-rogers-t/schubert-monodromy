module

public import ThreeGlobal.ExchangeLRRepeatSearch
public import ThreeGlobal.ExchangeLRPureStep

/-! Integrate the repeated-arm search at ordinary ranks. The reduction lemma
also accepts any search satisfying the same local output identities. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Repeat

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n d : ℕ}
    {ar : ι → Arrows n L} {r b : VectorZ ι n}
    [Fintype ι] [Encodable ι] [DecidableEq ι]

def steps (T : Pure.Tests ι n) : Engine.Search ι n where
  meet r := meetRank (Pure.meet T r) r
  low r c := lowerRank (Pure.lower T r c) r c
  high r w := upperRank (Pure.upper T r w) r w

/-- Only ordinary arms and their complements are used after saturation. -/
structure Correct (S : Engine.Search ι n) : Prop where
  outputs : ∀ {K L : Type} [Field K] [Field L] [Algebra K L] [CharZero K] [IsAlgClosed L]
    {ar : ι → Arrows n L} {r b : VectorZ ι n} (_q : Problem K ar r)
    (_a : ∀ z, r (armSource z) ≤ r (armTarget z))
    (_c : ∀ z, (dims ι n - r) (armSource z) ≤ (dims ι n - r) (armTarget z))
    (_m : Minimum ar r b) {X Y : Fiber ar r} (_e : Edge b X Y)
    {U R : Packet ι n L} (_w : Window ar X.val Y.val U R),
    S.meet r = rk (X.val ⊓ Y.val) ∧
    S.low r (dims ι n - rk (X.val ⊔ Y.val)) = rk U ∧
    S.high r (rk (X.val ⊓ Y.val) + rk U) = rk R

variable [CharZero K] [IsAlgClosed L] {T : Pure.Tests ι n} {S : Engine.Search ι n}

theorem tests (ok : Pure.Valid T) (q : Problem K ar r) (P : Fiber ar r)
    (a : ∀ z, r (armSource z) ≤ r (armTarget z))
    (c : ∀ z, (dims ι n - r) (armSource z) ≤ (dims ι n - r) (armTarget z)) :
    Pure.meet T r = Joint.Fast.meetTest r ∧
    Pure.lower T r = Joint.Fast.lowerTest r ∧
    Pure.upper T r = Joint.Fast.upperTest r := by
  obtain ⟨_,h,⟨Q⟩⟩ := Pure.complex_copy q P
  exact Pure.tests ok h Q a c

theorem outputs (ok : Pure.Valid T) : Correct (steps T) := by
  constructor
  intro K L _ _ _ _ _ ar r b q a c m X Y e U R w
  obtain ⟨h₁,h₂,h₃⟩ := tests ok q X a c
  exact ⟨nearest q m e h₁,greatest q (X := X) w.low (grouped_exterior q X Y) (congrFun h₂ _),
    least q (X := X) w.high (grouped_window q X Y w) (congrFun h₃ _)⟩

theorem reduce_eq (ok : Correct S) (e : Fin d ≃ ι) (q : Problem K ar r)
    (a : ∀ z, r (armSource z) ≤ r (armTarget z))
    (c : ∀ z, (dims ι n - r) (armSource z) ≤ (dims ι n - r) (armTarget z))
    [Nontrivial (Fiber ar r)] (D : ℕ) :
    Engine.reduce S e r D = Engine.reduce (Pure.jacobian ι n) e r D := by
  obtain ⟨b,m⟩ := q.minimum
  obtain ⟨X,Y,g⟩ := m.attains
  obtain ⟨U,R,w⟩ := window_exists q.free X.property.1 Y.property.1
  obtain ⟨h₁,h₂,h₃⟩ := ok.outputs q a c m g w
  obtain ⟨t₁,t₂,t₃⟩ := Pure.jacobian_correct.outputs q m g w
  dsimp only [Engine.reduce]
  rw [h₁,t₁,show r+r-rk (X.val ⊓ Y.val) = rk (X.val ⊔ Y.val) by
    rw [rk_sup,X.property.2,Y.property.2],h₂,t₂,h₃,t₃]

open Saturate

theorem step_correct (ok : Correct S) (e : Fin d ≃ ι) (q : Problem K ar r)
    (P : Fiber ar r) [Nontrivial (Fiber ar (close r))] (D : ℕ) :
    Engine.reduce S e (close r) D = Engine.reduce (Pure.jacobian ι n) e (close r) D := by
  refine reduce_eq ok e (close_problem q P) ?_ ?_ D
  · intro z
    rw [← rank_hull q P]
    exact increasing q.free (keep ar P.val) z
  intro z
  rw [← rank_hull q P]
  exact Saturate.residual ar P.val z

theorem step_eq (ok : Pure.Valid T) (e : Fin d ≃ ι) (q : Problem K ar r)
    (P : Fiber ar r) [Nontrivial (Fiber ar (close r))] (D : ℕ) :
    Engine.reduce (steps T) e (close r) D = Engine.reduce (Pure.steps T) e (close r) D :=
  (step_correct (outputs ok) e q P D).trans (Pure.step_correct ok e q P D).symm

end ThreePlane.Compute.LR.Repeat
