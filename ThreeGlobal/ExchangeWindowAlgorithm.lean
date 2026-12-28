module

public import ThreeGlobal.ExchangeWindowActual
public import ThreeGlobal.ExchangeWindowStop
public import ThreeGlobal.ExchangeWindowGuard

/-! A total arity-adaptive partition classifier. The numerical degree
is reconstructed at the end, by multiplying the subset degrees. -/

@[expose] public section
namespace ThreePlane.Compute.LocalTests

open Equiv ThreePlane.Frame ThreePlane.Profile ThreePlane.Duality ThreePlane.Bridge
open ThreePlane.Exchange.Wreath ThreePlane.Exchange.Wreath.Local

variable {ι : Type} [Fintype ι] [Encodable ι] {k m n L : ℕ} {a : ι → Fin k → ℕ}

/-- Cache the positive support across windows. Every query in the last
argument asks for exactly t+2 solutions, with t+2 at most L. The separate
pair and triple tests are always permitted when L ≥ 3. -/
def survey (n m : ℕ) (a : ι → Fin k → ℕ) : ℕ → List (ℕ × ℕ) :=
  let bs := symbols n m a
  fun L => recover (splitAt n m a) (Local.restrict L (inspectAt n m a)) L bs

theorem survey_eq {K : Type} [Field K] [CharZero K] {xs : List (ℕ × ℕ)}
    (s : Shape a n m) (h : Tower (geometricAction K n m a) xs) (L : ℕ) :
    survey n m a L = truncate L xs := by
  simp only [survey,restricted]
  exact window_of_tower s h L

theorem survey_stops (s : Shape a n m) (hit : adjacent n m a 0 1 = true) :
    ∃ L, 3 ≤ L ∧ uncapped L (survey n m a L) = true := by
  let F := AlgebraicClosure ℚ
  obtain ⟨xs,g,_⟩ := tower_of_shape F s ((singleton_iff F s).mp hit)
  exact full_stops g.parameters (survey_eq s g)

theorem no_pair {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {xs : List (ℕ × ℕ)}
    (s : Shape a n m) (g : Tower (geometricAction K n m a) xs) :
    symbols n m a = [] ↔ xs = [] := by
  have pos : 0 < genericDegree K n m a :=
    Nat.card_pos_iff.mpr ⟨g.full.nonempty,(geometric_cell_finite K s).1⟩
  obtain ⟨ys,z,num,o⟩ := geometry s pos
  obtain rfl := g.unique num.tower
  rw [← List.length_eq_zero_iff,(observe s num o 3).1]
  cases g with
  | point _ => exact iff_of_true rfl rfl
  | @layer _ _ _ _ _ _ _ _ _ _ _ j e tail _ lo =>
    change j + offDiagonal tail = 0 ↔ _ :: _ = []
    exact iff_of_false (by omega) (by simp)

/-- The second component is the arity budget at the last pass. An empty
fiber needs only the initial single-solution query. -/
def complete (s : Shape a n m) : Answer × ℕ :=
  if h : adjacent n m a 0 1 = true then
    if symbols n m a = [] then (.positive 1 [],2)
    else
      let res := Local.full (survey n m a) (survey_stops s h)
      (answer (some res.2), res.1)
  else (.zero,1)

def limit : Answer → ℕ
  | .invalid _ => 0
  | .zero => 1
  | .positive _ xs => max 2 (neededArity xs)

theorem complete_eq (s : Shape a n m) :
    complete s = (answer (compute s),limit (answer (compute s))) := by
  let F := AlgebraicClosure ℚ
  rw [complete]
  split
  next h =>
    obtain ⟨xs,g,t,_⟩ := tower_of_shape F s ((singleton_iff F s).mp h)
    rw [(compute_eq_some F s xs).mpr ⟨g,t⟩]
    split
    next e =>
      obtain rfl := (no_pair s g).mp e
      rfl
    next ne =>
      have le := three_le_neededArity g.parameters (mt (no_pair s g).mpr ne)
      simp only [full_eq g.parameters (survey_eq s g),answer,limit,max_eq_right le,
        max_eq_right (show 2 ≤ neededArity xs by omega)]
  next h =>
    rw [(compute_eq_none F s).mpr (Nat.eq_zero_of_not_pos (mt (singleton_iff F s).mpr h))]
    rfl

def withLimit (k m : ℕ) (l : List (List ℕ)) : Answer × ℕ :=
  match h : validate k m l with
  | some e => (.invalid e,0)
  | none => complete ((validate_eq_none_iff ..).mp h).2

theorem withLimit_eq (k m : ℕ) (l : List (List ℕ)) :
    withLimit k m l = (classify k m l,limit (classify k m l)) := by
  rw [withLimit]
  split
  next e h => rw [(classify_invalid ..).mpr h]; rfl
  next h =>
    rw [classify_valid ((validate_iff_validInput ..).mp h)]
    exact complete_eq _

def byWindow (k m : ℕ) (l : List (List ℕ)) : Answer := (withLimit k m l).1

theorem byWindow_eq (k m : ℕ) (l : List (List ℕ)) :
    byWindow k m l = classify k m l := by rw [byWindow,withLimit_eq]

end ThreePlane.Compute.LocalTests
