module

public import ThreeGlobal.ExchangeViewDecode
public import ThreeGlobal.ExchangeWindowAlgorithm
public import ThreeGlobal.ExchangeRowSolve

/-!
# A partition solver with a sharp uniform observation bound after degree

The general solver computes the degree itself first. The observation
bound applies to the second stage only. No test at the second stage
uses a supplied point or a supplied numbering.
-/

@[expose] public section
namespace ThreePlane.Compute.LocalTests

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Duality ThreePlane.Bridge
open ThreePlane.Exchange.Wreath ThreePlane.Exchange.Wreath.Local

variable {ι : Type} [Fintype ι] [Encodable ι] {k m n L : ℕ} {a : ι → Fin k → ℕ}
    {xs : List (ℕ × ℕ)}

def observeAt (n m : ℕ) (a : ι → Fin k → ℕ) (L : ℕ) : List (ℕ × ℕ) :=
  if L ≤ 1 then []
  else if L = 2 then [((symbols n m a).length,0)]
  else survey n m a L

theorem observeAt_eq {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (s : Shape a n m) (h : Tower (geometricAction K n m a) xs) (L : ℕ) :
    observeAt n m a L = view L xs := by
  have pos : 0 < genericDegree K n m a :=
    Nat.card_pos_iff.mpr ⟨h.full.nonempty,(geometric_cell_finite K s).1⟩
  obtain ⟨ys,z,num,o⟩ := geometry s pos
  obtain rfl := h.unique num.tower
  unfold observeAt view
  rw [(observe s num o L).1,survey_eq s h]

def withDegree (n m : ℕ) (a : ι → Fin k → ℕ) (d : ℕ) : Answer :=
  if d = 0 then .zero
  else
    let L := degreeLimit d
    .positive d (decodeView d L (observeAt n m a L))

theorem withDegree_eq {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (s : Shape a n m) {d : ℕ} (h : d = genericDegree K n m a) :
    withDegree n m a d = answer (compute s) := by
  subst d
  rw [withDegree]
  split
  next zero =>
    rw [(compute_eq_none K s).mpr zero]
    rfl
  next ne =>
    obtain ⟨ys,g,t,_⟩ := tower_of_shape K s (Nat.pos_of_ne_zero ne)
    rw [(compute_eq_some K s ys).mpr ⟨g,t⟩]
    dsimp only
    rw [observeAt_eq s g,decodeView_eq g.parameters g.degree.symm le_rfl]
    exact congrArg (fun d => Answer.positive d ys) g.degree

def byDegreeWindow (k m : ℕ) (l : List (List ℕ)) : Answer :=
  match h : validate k m l with
  | some e => .invalid e
  | none =>
    let s := ((validate_eq_none_iff k m l).mp h).2
    withDegree (k+m) m (rows k l) (Row.degree s)

theorem byDegreeWindow_eq (k m : ℕ) (l : List (List ℕ)) :
    byDegreeWindow k m l = classify k m l := by
  rw [byDegreeWindow]
  split
  next e h => exact ((classify_invalid ..).mpr h).symm
  next h =>
    rw [classify_valid ((validate_iff_validInput ..).mp h)]
    exact withDegree_eq _ (Row.degree_eq (AlgebraicClosure ℚ) _)

end ThreePlane.Compute.LocalTests
