module

public import ThreeGlobal.ExchangeLRPureRun
public import ThreeGlobal.ExchangeLRInside

/-! The monodromy algorithm using ordinary products on the ambient, restriction and quotient Grassmannians. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Pure

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

open ThreePlane.Duality Wreath
variable [Fintype ι] [Encodable ι] [DecidableEq ι] {a : ι → Fin k → ℕ} {d : ℕ}

def products (e : Fin d ≃ ι) (n : ℕ) : Tests ι n :=
  ⟨Inside.fitsWith e,fun r z => Inside.fitsWith e (dims ι n - r) (z-r)⟩

theorem products_valid (e : Fin d ≃ ι) : Valid (products e n) := by
  constructor
  intro r u q H a b
  constructor
  · intro z
    exact Bool.eq_iff_iff.mpr ((Inside.belowWith q H a e z).trans (Profiles.below q H z).symm)
  intro z
  have t := Inside.aboveWith q H b e (z-r)
  rw [add_sub_cancel] at t
  exact Bool.eq_iff_iff.mpr (t.trans (Profiles.above q H z).symm)

variable {S : Tests ι n}

def levels (S : Tests ι n) (s : Shape a n m) (e : Fin d ≃ ι) (D : ℕ) :
    Option (List (ℕ × ℕ)) :=
  if D = 0 then none else
    some (run S e (depth k m (Fintype.card ι)) (ranks (heights s) k) D)

theorem levels_eq (ok : Valid S) (s : Shape a n m) (e : Fin d ≃ ι) (D : ℕ)
    (h : D = genericDegree ℚ n m a) : levels S s e D = compute s := by
  rw [levels]
  cases t : compute s with
  | none =>
    rw [ite_eq_left (h.trans ((compute_eq_none ℚ s).mp t))]
  | some xs =>
    let C := AlgebraicClosure ℚ
    have z := (agree s).2.trans t
    have g := (tower_geometric C s xs).mp z
    obtain ⟨L,_,_,_,ar,hi,⟨u⟩⟩ := packet_bridge C s
    have q : Problem C ar (ranks (heights s) k) := ⟨hi,euler_shape s⟩
    have v := g.transfer u.same
    have pos := Nat.card_pos_iff.mpr ⟨v.full.nonempty,q.finite⟩
    have de : D = Nat.card (Fiber ar (ranks (heights s) k)) :=
      h.trans ((packet_degree ℚ s).symm.trans (degree_eq q))
    rw [de,ite_eq_right pos.ne',run_exact ok e q pos v _ (shape_length s z).1]

def solve (S : Tests ι n) (s : Shape a n m) (e : Fin d ≃ ι) : Answer :=
  answer (levels S s e (Product.degree (Product.ofShape s e)))

theorem solve_eq (ok : Valid S) (s : Shape a n m) (e : Fin d ≃ ι) :
    solve S s e = answer (compute s) := by
  rw [solve,levels_eq ok s e _ (Product.generic_degree ℚ s e).symm]

def fromPartitions (k m : ℕ) (l : List (List ℕ)) : Answer :=
  match h : validate k m l with
  | some e => .invalid e
  | none => solve (products (Equiv.refl _) (k+m)) ((validate_eq_none_iff k m l).mp h).2 (Equiv.refl _)

theorem fromPartitions_eq (k m : ℕ) (l : List (List ℕ)) :
    fromPartitions k m l = Compute.classify k m l := by
  unfold fromPartitions Compute.classify
  split <;> split <;> first | exact solve_eq (ι := Fin l.length) (products_valid _) _ _ | grind

end ThreePlane.Compute.LR.Pure
