module

public import ThreeGlobal.ExchangeLocalPalette
public import ThreeGlobal.ExchangeLocalTestsSearch
public import ThreeGlobal.ExchangeClassifier

/-! Computing every level from attainable pairs, triples and equidistant
configurations alone. Only actual geometric distances are used in queries. -/

@[expose] public section
namespace ThreePlane.Compute.LocalTests

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Duality ThreePlane.Bridge
open ThreePlane.Exchange.Wreath ThreePlane.Exchange.Wreath.Local

variable {ι : Type} [Fintype ι] [Encodable ι] {k m n : ℕ} {a : ι → Fin k → ℕ}

def seen (n m : ℕ) (a : ι → Fin k → ℕ) (i : ℕ) : Bool :=
  adjacent n m a (i+1) 2

theorem seen_iff (K : Type) [Field K] [CharZero K] (s : Shape a n m) (i : ℕ) :
    seen n m a i = true ↔
      ∃ x y : ↥(solutions (geometricCell K ι n) a m), delta x y = i+1 := by
  rw [seen,adjacent_iff K s]
  constructor
  · rintro ⟨f,h⟩
    exact ⟨_,_,h 0 1 (by decide)⟩
  rintro ⟨x,y,hit⟩
  change k - (profile x y).1 = i+1 at hit
  have rev : k - (profile y x).1 = i+1 := (delta_symm y x).trans hit
  refine ⟨![x,y],?_⟩
  intro u v ne
  fin_cases u <;> fin_cases v <;> first | exact hit | exact rev | contradiction

def label (s : Shape a n m) (i : ℕ) : ℕ :=
  if boundary n m a (i+1) then (cliqueSize s (Nat.succ_pos i)).1 else 0

theorem label_eq (K : Type) [Field K] [CharZero K] (s : Shape a n m) (i v : ℕ)
    (h : Marks (delta (K := K) (a := a) (n := n) (m := m)) (i+1) v) :
    label s i = v := by
  have test : boundary n m a (i+1) = true ↔
      Closed (delta (K := K) (a := a) (n := n) (m := m)) (i+1) :=
    boundary_iff K s _
  rw [Marks] at h
  rw [label]
  split at h
  next e => rw [ite_eq_right (mt test.mp h),e]
  rw [ite_eq_left (test.mpr h.1)]
  have ok (t : ℕ) := (cliqueSize_spec K s (Nat.succ_pos i) t).symm.trans (h.2 t)
  exact le_antisymm ((ok _).mp le_rfl) ((ok _).mpr le_rfl)

def signature (s : Shape a n m) : List ℕ :=
  ((List.range k).filter (seen n m a)).map (label s)

theorem signature_eq (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (s : Shape a n m)
    (pos : 0 < genericDegree K n m a) :
    ∃ xs, Tower (geometricAction K n m a) xs ∧
      signature s = code xs ∧ Local.read (signature s) = (0,xs) := by
  obtain ⟨xs,z,num,o⟩ := geometry s pos
  have e : signature s = code xs := sample num o (seen_iff K s) (label_eq K s)
  exact ⟨xs,num.tower,e,by rw [e,read_code (bounds num)]⟩

def solve (s : Shape a n m) : Answer :=
  if adjacent n m a 0 1 then answer (some (Local.read (signature s)).2) else .zero

theorem singleton_iff (K : Type) [Field K] [CharZero K] (s : Shape a n m) :
    adjacent n m a 0 1 = true ↔ 0 < genericDegree K n m a := by
  rw [adjacent_iff K s,genericDegree,Nat.card_pos_iff,and_iff_left (geometric_cell_finite K s).1]
  exact ⟨fun ⟨f,_⟩ => ⟨f 0⟩,fun ⟨P⟩ => ⟨fun _ => P,
    fun i j h => (h (Subsingleton.elim i j)).elim⟩⟩

theorem solve_eq (s : Shape a n m) : solve s = answer (compute s) := by
  let K := AlgebraicClosure ℚ
  rw [solve]
  split
  next h =>
    obtain ⟨xs,g,_,e⟩ := signature_eq K s ((singleton_iff K s).mp h)
    rw [e,(compute_eq_some K s xs).mpr ⟨g,(incidence_tower_iff K s).mpr g⟩]
  next h =>
    rw [(compute_eq_none K s).mpr (Nat.eq_zero_of_not_pos (mt (singleton_iff K s).mpr h))]
    rfl

def byCliques (k m : ℕ) (l : List (List ℕ)) : Answer :=
  match h : validate k m l with
  | some e => .invalid e
  | none => solve ((validate_eq_none_iff ..).mp h).2

theorem byCliques_eq (k m : ℕ) (l : List (List ℕ)) :
    byCliques k m l = classify k m l := by
  rw [byCliques]
  split
  next e h => exact ((classify_invalid ..).mpr h).symm
  next h =>
    rw [classify_valid ((validate_iff_validInput ..).mp h)]
    exact solve_eq _

end ThreePlane.Compute.LocalTests
