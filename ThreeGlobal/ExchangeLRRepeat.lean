module

public import ThreeGlobal.ExchangeLRRepeatRun
public import ThreeGlobal.ExchangeLRPure

/-! Any search correct on ordinary arms suffices at every recursion. The default reuses equal arms. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Repeat

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

open ThreePlane.Duality Wreath
variable [Fintype ι] [Encodable ι] [DecidableEq ι] {a : ι → Fin k → ℕ} {d : ℕ}

variable {S : Engine.Search ι n}

def levels (S : Engine.Search ι n) (s : Shape a n m) (e : Fin d ≃ ι) (D : ℕ) :
    Option (List (ℕ × ℕ)) :=
  if D = 0 then none else
    some (run S e (depth k m (Fintype.card ι)) (ranks (heights s) k) D)

theorem levels_eq (ok : Correct S) (s : Shape a n m) (e : Fin d ≃ ι) (D : ℕ)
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

def solve (S : Engine.Search ι n) (s : Shape a n m) (e : Fin d ≃ ι) : Answer :=
  answer (levels S s e (Product.degree (Product.ofShape s e)))

theorem solve_eq (ok : Correct S) (s : Shape a n m) (e : Fin d ≃ ι) :
    solve S s e = answer (compute s) := by
  rw [solve,levels_eq ok s e _ (Product.generic_degree ℚ s e).symm]

/-- Interface for an alternative search, including validation and zero degree. -/
def fromPartitionsWith (k m : ℕ) (l : List (List ℕ))
    (S : Engine.Search (Fin l.length) (k+m)) : Answer :=
  match h : validate k m l with
  | some e => .invalid e
  | none => solve S ((validate_eq_none_iff k m l).mp h).2 (Equiv.refl _)

theorem fromPartitionsWith_eq (k m : ℕ) (l : List (List ℕ))
    (S : Engine.Search (Fin l.length) (k+m)) (ok : Correct S) :
    fromPartitionsWith k m l S = Compute.classify k m l := by
  unfold fromPartitionsWith Compute.classify
  split <;> split <;> first | exact solve_eq ok _ _ | grind

/-- The ordinary LR search with repeated-arm pruning. -/
def fromPartitions (k m : ℕ) (l : List (List ℕ)) : Answer :=
  fromPartitionsWith k m l (steps (Pure.products (Equiv.refl _) (k+m)))

theorem fromPartitions_eq (k m : ℕ) (l : List (List ℕ)) :
    fromPartitions k m l = Compute.classify k m l :=
  fromPartitionsWith_eq k m l _ (outputs (Pure.products_valid _))

end ThreePlane.Compute.LR.Repeat
