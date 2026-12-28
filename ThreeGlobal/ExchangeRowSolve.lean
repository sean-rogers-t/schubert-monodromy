module

public import ThreeGlobal.ExchangeRowSystem
public import ThreeGlobal.ExchangeExtract
import Mathlib.Data.Nat.Find

/-!
# Two algebraic systems suffice to certify the entire histogram

First compute d with successive degree thresholds. Then test candidate
distance rows at d points. The winning row and the proof that d+1 is
impossible will suffice, regardless of how many tests were made.
-/

@[expose] public section
namespace ThreePlane.Compute.Row

open Module ThreePlane.Frame ThreePlane.Profile ThreePlane.Place ThreePlane.Duality
open ThreePlane.Exchange.Wreath ThreePlane.Bridge Encodable

variable {K ι : Type} [Fintype ι] [Encodable ι] {n k m c : ℕ} {a : ι → Fin k → ℕ}

local instance strictEncodable (ι : Type) [Encodable ι] (n : ℕ) :
    Encodable ↥(strictIndices ι n) :=
  inferInstanceAs (Encodable {t : ι × Fin n × Fin n // t.2.1 < t.2.2})

local instance strictDecidable (ι : Type) [Encodable ι] (n : ℕ) :
    DecidableEq ↥(strictIndices ι n) := Encodable.decidableEqOfEncodable _

/-- Keep even a contradictory empty clause in one system. -/
def system (n m : ℕ) (a : ι → Fin k → ℕ) (c : ℕ) (r : Option (Fin c → Fin (k+1))) :
    List (Term ↥(strictIndices ι n) (Option (Vars n k c))) :=
  QF.Compact.equations ((QF.Compact.parse (formula n m a c r)).getD ([],[]))

def test (n m : ℕ) (a : ι → Fin k → ℕ) (c : ℕ) (r : Option (Fin c → Fin (k+1))) :
    Bool := Code.solve (system n m a c r)

private theorem extend_parameters {K L E T : Type} [Field K] [CharZero K]
    [Field L] [Field E] [Algebra K L] [Algebra L E]
    {x : T → L} (h : AlgebraicIndependent K x) :
    AlgebraicIndependent ℤ ((algebraMap L E) ∘ x) := by
  have h' : AlgebraicIndependent ℤ x := h.restrictScalars
    (show Function.Injective (algebraMap ℤ K) from Int.cast_injective)
  let f := (algebraMap L E).toIntAlgHom
  exact h'.map (f := f) f.injective.injOn

theorem system_iff {E : Type} [Field E] [IsAlgClosed E] (hn : n = k + m)
    (x : ↥(strictIndices ι n) → E) (r : Option (Fin c → Fin (k+1))) :
    Sat x (system n m a c r) ↔ Realizes (PairSystem.flagFrame x) a m r := by
  obtain ⟨b,hb⟩ := recognized n m a c r
  rw [system,hb,Option.getD_some,QF.Compact.equations_iff]
  exact (exists_congr fun y => QF.Compact.parse_iff x y hb).trans (formula_iff hn x r)

set_option maxHeartbeats 600000 in
theorem test_iff (K : Type) [Field K] [CharZero K] (s : Shape a n m) (c : ℕ)
    (r : Option (Fin c → Fin (k+1))) :
    test n m a c r = true ↔ Realizes (geometricCell K ι n) a m r := by
  exact (Code.solve_iff (system n m a c r) _ (extend_parameters (E := Generic K ι n)
    (cellVariables_independent K ι n))).trans (system_iff s.size _ r)

theorem threshold (K : Type) [Field K] [CharZero K] (s : Shape a n m) (c : ℕ) :
    test n m a c none = true ↔ c ≤ genericDegree K n m a := by
  let Ω := ↥(solutions (geometricCell K ι n) a m)
  let : Finite Ω := (geometric_cell_finite K s).1
  let : Fintype Ω := Fintype.ofFinite Ω
  rw [test_iff K s]
  change _ ↔ c ≤ Nat.card Ω
  rw [Nat.card_eq_fintype_card]
  constructor
  · rintro ⟨f,_⟩
    exact (Fintype.card_fin c).symm.trans_le (Fintype.card_le_of_injective f f.injective)
  intro h
  obtain ⟨f⟩ : Nonempty (Fin c ↪ Ω) :=
    Function.Embedding.nonempty_of_card_le ((Fintype.card_fin c).trans_le h)
  exact ⟨f,by simp [Fits]⟩

theorem stop (s : Shape a n m) : ∃ d, test n m a (d+1) none ≠ true :=
  ⟨genericDegree ℚ n m a,fun h => Nat.not_succ_le_self _ ((threshold ℚ s _).mp h)⟩

def degree (s : Shape a n m) : ℕ := Nat.find (stop s)

theorem degree_eq (K : Type) [Field K] [CharZero K] (s : Shape a n m) :
    degree s = genericDegree K n m a := by
  refine le_antisymm (Nat.find_min' (stop s) ?_) ?_
  · exact fun h => Nat.not_succ_le_self _ ((threshold K s _).mp h)
  by_contra! h
  exact Nat.find_spec (stop s) ((threshold K s _).mpr h)

theorem feasible (s : Shape a n m) :
    ∃ r : Fin (degree s) → Fin (k+1), test n m a (degree s) (some r) = true := by
  let Ω := ↥(solutions (geometricCell ℚ ι n) a m)
  let : Finite Ω := (geometric_cell_finite ℚ s).1
  let f : Fin (degree s) ≃ Ω := (Finite.equivFinOfCardEq (degree_eq ℚ s).symm).symm
  let r : Fin (degree s) → Fin (k+1) := fun q =>
    let p : Fin (degree s) := ⟨0,lt_of_le_of_lt (Nat.zero_le _) q.isLt⟩
    ⟨k - (profile (f p) (f q)).1, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
  refine ⟨r,(test_iff ℚ s _ _).mpr ⟨f.toEmbedding,?_⟩⟩
  rintro p q d hd hp
  obtain rfl := Option.some.inj hd
  have e : p = ⟨0,lt_of_le_of_lt (Nat.zero_le _) q.isLt⟩ := Fin.ext hp
  rw [e]
  rfl

def row (s : Shape a n m) :
    {r : Fin (degree s) → Fin (k+1) // test n m a (degree s) (some r) = true} :=
  let t := fun r => test n m a (degree s) (some r)
  let xs := sortedUniv (Fin (degree s) → Fin (k+1))
  have ok : (xs.find? t).isSome := by
    obtain ⟨r,hr⟩ := feasible s
    exact List.find?_isSome.mpr ⟨r,mem_sortedUniv r,hr⟩
  ⟨_,List.find?_some (p := t) (Option.some_get ok).symm⟩

end ThreePlane.Compute.Row
