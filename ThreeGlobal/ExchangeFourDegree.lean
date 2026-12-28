module

public import ThreeGlobal.ExchangeFourThreshold
public import ThreeGlobal.ExchangePieriGeometry

/-! A closed degree formula for at most four positive row differences.
We allow any number of additional partitions with equal rows. -/

@[expose] public section
namespace ThreePlane.Compute.Four

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Duality ThreePlane.Compute.Pieri
open ThreePlane.Exchange.Simplify.Common

variable {ι : Type} [Fintype ι] {m n : ℕ} {a : ι → Fin 2 → ℕ}

def margin (m : ℕ) (a : ι → Fin 2 → ℕ) : ℕ :=
  if h : (active a).Nonempty then
    (active a).inf' h fun i => min (weight a i) (width m a - weight a i)
  else 0

theorem margin_iff (card : (active a).card = 4) {t : ℕ} (ht : 0 < t) :
    t ≤ margin m a ↔ Margin (active a) (weight a) (width m a) t := by
  unfold margin Margin
  rw [dite_eq_left (Finset.card_pos.mp (show 0 < (active a).card by omega)),Finset.le_inf'_iff]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  omega

/-- The formula counts zero, one, and higher degrees in one expression. -/
def degree (m : ℕ) (a : ι → Fin 2 → ℕ) : ℕ :=
  if Pieri.Balanced m a then if (active a).card ≤ 3 then 1 else margin m a + 1
  else 0

theorem degree_eq (K : Type) [Field K] [CharZero K] (s : Shape a n m)
    (small : (active a).card ≤ 4) :
    degree m a = genericDegree K n m a := by
  obtain rfl := s.size
  unfold degree
  split
  next ok =>
    split
    next tiny => exact (few K s ok tiny).symm
    next four =>
      have card : (active a).card = 4 := by omega
      have positive := (Pieri.positive_iff K s).mpr ok
      have eq (t : ℕ) (ht : 0 < t) : t < genericDegree K (2+m) m a ↔ t ≤ margin m a :=
        (threshold K s card ht).trans (margin_iff card ht).symm
      have := eq (genericDegree K (2+m) m a) positive
      have := eq (margin m a + 1) (by omega)
      omega
  next bad =>
    have := mt (Pieri.positive_iff K s).mp bad
    omega

theorem classify_rows_eq {l : List (List ℕ)} (v : ValidInput 2 m l)
    (small : (active (rows 2 l)).card ≤ 4) :
    classify 2 m l = single (degree m (rows 2 l)) := by
  rw [classify_low ℚ v (.inl (by omega)),degree_eq ℚ ((validInput_iff ..).mp v).2 small]

theorem classify_cols_eq {k : ℕ} {l : List (List ℕ)} (v : ValidInput k 2 l)
    (small : (active (fun i => twoColumns (rows k l i))).card ≤ 4) :
    classify k 2 l = single (degree k (fun i => twoColumns (rows k l i))) := by
  have s := ((validInput_iff ..).mp v).2
  rw [classify_low ℚ v (.inl (by omega)),genericDegree,dual_degree ℚ s.size s.rows s.bound]
  exact congrArg single (degree_eq ℚ (transpose_shape s) small).symm

end ThreePlane.Compute.Four
